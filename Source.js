// ==UserScript==
// @name         AniList AutoLiker by ~Shipuu
// @namespace    http://tampermonkey.net/
// @version      9.5
// @description  Auto-like AniList activities with cache, auto-continue, status overlay, and a debug tool
// @match        https://anilist.co/*
// @noframes
// @grant        GM_xmlhttpRequest
// @connect      anilist.co
// @connect      graphql.anilist.co
// ==/UserScript==

(function () {
'use strict';

// ===== SETTINGS =====
const DEFAULT_BLACKLIST = ["Shipuu"];   // isi awal blacklist (hanya dipakai saat belum pernah disimpan)
const BLACKLIST_KEY = "al_blacklist";   // blacklist disimpan permanen, dikelola lewat menu Blacklist
const DELAY = 0;                  // jeda per worker (ms); 0 = tanpa jeda
const CONCURRENCY = 20;            // jumlah request like yang jalan bersamaan
const CACHE_KEY = "al_liked_cache";       // HANYA activity yang benar-benar sudah ter-like
const SKIP_KEY = "al_skip_cache";         // activity yang tidak bisa di-like (permanen), terpisah dari liked
const PENDING_KEY = "al_pending_restore"; // activity yang tidak sengaja ter-unlike dan harus di-like lagi

const RATE_LIMIT_WAIT = 65;        // detik (minimal), dinaikkan otomatis kalau server kirim Retry-After
const SCROLL_STEP = 90;            // px per tick
const SCROLL_TICK = 50;            // ms per tick
const SCROLL_MAX_WAIT = 20000;     // ms cari activity baru sebelum dianggap habis
const LOAD_MORE_COOLDOWN = 1500;   // ms jeda antar klik Load More
const MAX_CONSECUTIVE_ERRORS = 3;  // berhenti kalau error GraphQL tak dikenal berturut-turut

const REQUEST_TIMEOUT = 15000;     // ms, batas waktu tiap request
const MAX_ATTEMPTS = 3;            // percobaan per activity sebelum dilewati selama sesi ini
const TRANSIENT_STREAK_LIMIT = 4;  // gagal tanpa respons jelas berturut-turut -> dianggap rate limit
const SUSPECT_CYCLES_MAX = 4;      // siklus "dugaan rate limit" tanpa satu pun sukses -> auto mode berhenti

const LIKE_LIMIT = 30;             // batas like per jendela waktu dari AniList
const LIMIT_WINDOW_MS = 60000;     // lebar jendela (ms); lewat dari ini hitungan di-reset

const SITE_ENDPOINT = "https://anilist.co/graphql";
const API_ENDPOINT = "https://graphql.anilist.co";
const MANUAL_TOKEN_KEY = "al_manual_token";

const TOGGLE_MUTATION = `
mutation($id:Int,$type:LikeableType){
    ToggleLike:ToggleLikeV2(id:$id,type:$type){
        ... on ListActivity { id isLiked }
        ... on TextActivity { id isLiked }
        ... on MessageActivity { id isLiked }
    }
}`;

// Query baca-saja (idempotent) untuk memastikan status like tanpa mengubah apa pun
const STATE_QUERY = `
query($id:Int){
    Activity(id:$id){
        ... on ListActivity { id isLiked }
        ... on TextActivity { id isLiked }
        ... on MessageActivity { id isLiked }
    }
}`;

const PROBE_QUERY = "query{Viewer{id name}}";

// ===== STATE =====
function loadSet(key) {
    try {
        return new Set(JSON.parse(localStorage.getItem(key) || "[]"));
    } catch (e) {
        return new Set();
    }
}

// replace=false: digabung dengan isi storage (aman kalau ada 2 tab); replace=true: timpa penuh
function saveSet(key, set, replace) {
    try {
        let out = set;

        if (!replace) {
            const stored = JSON.parse(localStorage.getItem(key) || "[]");
            out = new Set([...stored, ...set]);
        }

        localStorage.setItem(key, JSON.stringify([...out]));
    } catch (e) { /* storage penuh / diblokir: abaikan, jangan sampai script macet */ }
}

const likedCache = loadSet(CACHE_KEY);
const skipCache = loadSet(SKIP_KEY);
const pendingRestore = loadSet(PENDING_KEY);

// Blacklist: Map huruf-kecil -> nama asli (perbandingan tidak peka huruf besar/kecil)
function loadBlacklist() {

    const fallback = () => new Map(DEFAULT_BLACKLIST.map(n => [n.toLowerCase(), n]));

    try {

        const raw = localStorage.getItem(BLACKLIST_KEY);

        if (raw === null) return fallback();

        const arr = JSON.parse(raw);

        if (!Array.isArray(arr)) return fallback();

        return new Map(
            arr
                .filter(n => typeof n === "string" && n.trim())
                .map(n => [n.trim().toLowerCase(), n.trim()])
        );

    } catch (e) {
        return fallback();
    }
}

function saveBlacklist() {
    try {
        localStorage.setItem(BLACKLIST_KEY, JSON.stringify([...blacklist.values()]));
    } catch (e) { /* storage penuh / diblokir: abaikan */ }
}

let blacklist = loadBlacklist();

const sessionSkip = new Set();      // gagal berulang: dilewati selama sesi ini saja
const attempts = new Map();         // id -> jumlah percobaan gagal
const restoreFails = new Map();     // id -> jumlah gagal restore

let autoMode = false;
let busy = false;
let consecutiveErrors = 0;
let transientStreak = 0;
let suspectCycles = 0;
let lastRetryAfter = 0;

let workingTransport = null;
const badTransports = new Set();
let probePromise = null;

const startTs = Date.now();

// Hitungan like dalam jendela limit: setelah LIKE_LIMIT tercapai, 1 activity dipakai sebagai probe
let windowLikes = 0;
let windowStart = 0;

function currentWindowLikes() {

    if (windowStart && Date.now() - windowStart > LIMIT_WINDOW_MS) {
        windowLikes = 0;
        windowStart = 0;
    }

    return windowLikes;
}

function countLike() {

    if (!windowStart) windowStart = Date.now();

    windowLikes++;
}

function resetWindow() {
    windowLikes = 0;
    windowStart = 0;
}

function saveCache() {
    saveSet(CACHE_KEY, likedCache, false);
    saveSet(SKIP_KEY, skipCache, false);
    saveSet(PENDING_KEY, pendingRestore, true);
}

// Timer berbasis Web Worker: tidak diperlambat browser saat tab ada di background.
// Kalau Worker diblokir (mis. CSP), otomatis kembali ke setTimeout biasa.
const timerWaiters = new Map();
let timerSeq = 0;
let timerWorker = null;

try {

    const src = "self.onmessage=function(e){var d=e.data;setTimeout(function(){self.postMessage(d.id)},d.ms)};";
    const url = URL.createObjectURL(new Blob([src], { type: "text/javascript" }));

    timerWorker = new Worker(url);

    timerWorker.onmessage = e => {

        const w = timerWaiters.get(e.data);

        if (w) {
            timerWaiters.delete(e.data);
            clearTimeout(w.t);
            w.res();
        }
    };

    timerWorker.onerror = () => {

        timerWorker = null;

        for (const [id, w] of timerWaiters) {
            timerWaiters.delete(id);
            clearTimeout(w.t);
            setTimeout(w.res, Math.max(0, w.at + w.ms - Date.now()));
        }
    };

} catch (e) {
    timerWorker = null;
}

function sleep(ms) {

    return new Promise(resolve => {

        if (!timerWorker) {
            setTimeout(resolve, ms);
            return;
        }

        const id = ++timerSeq;
        const w = { res: resolve, ms, at: Date.now(), t: null };

        // Penjaga cadangan kalau worker diam-diam tidak merespons
        w.t = setTimeout(() => {
            if (timerWaiters.delete(id)) resolve();
        }, ms + 1500);

        timerWaiters.set(id, w);

        timerWorker.postMessage({ id, ms });
    });
}

// ===== DOM HELPERS =====

function isAlreadyLiked(btn) {
    if (!btn) return false;

    let el = btn;

    for (let i = 0; i < 3 && el; i++, el = el.parentElement) {
        if (el.classList && el.classList.contains("liked")) return true;
        if (el.getAttribute && el.getAttribute("aria-pressed") === "true") return true;
    }

    if (btn.querySelector(".liked")) return true;

    return false;
}

function idsIn(el) {

    const ids = new Set();

    el.querySelectorAll('a[href*="/activity/"]').forEach(a => {
        const m = (a.getAttribute("href") || "").match(/\/activity\/(\d+)/);
        if (m) ids.add(parseInt(m[1]));
    });

    return ids;
}

// Cari activity ID + container dari sebuah tombol like
function resolveActivity(btn) {

    const entry = btn.closest(".activity-entry");

    if (entry) {

        const ids = idsIn(entry);

        if (ids.size === 1) {
            return { id: [...ids][0], container: entry };
        }

        const dataNode = entry.closest("[data-id]");

        if (dataNode) {
            const id = parseInt(dataNode.getAttribute("data-id"));
            if (!isNaN(id)) return { id, container: entry };
        }
    }

    // Naik ke atas sampai ketemu container yang berisi tepat 1 link activity
    let el = btn.parentElement;

    for (let depth = 0; el && el !== document.body && depth < 15; depth++, el = el.parentElement) {

        const ids = idsIn(el);

        if (ids.size === 1) return { id: [...ids][0], container: el };
        if (ids.size > 1) return null;
    }

    // Halaman activity tunggal: /activity/12345
    const m = location.pathname.match(/^\/activity\/(\d+)/);

    if (m) {
        return {
            id: parseInt(m[1]),
            container: btn.closest(".activity-entry") || btn.parentElement
        };
    }

    return null;
}

function getUserName(container) {

    const a =
        container.querySelector('a.name[href^="/user/"]') ||
        container.querySelector('a[href^="/user/"]');

    if (!a) return null;

    return a
        .getAttribute("href")
        .replace("/user/", "")
        .replace(/\//g, "");
}

function getHeartButtons() {

    const set = new Set();

    // Struktur baru: <div class="button"><span class="count"/><svg data-icon="heart"/></div>
    document.querySelectorAll('svg[data-icon="heart"]').forEach(svg => {
        const btn = svg.closest(".button");
        if (btn) set.add(btn);
    });

    // Struktur lama
    document.querySelectorAll(".action.likes .button, .like-wrap .button").forEach(b => set.add(b));

    return [...set];
}

function isReplyButton(btn) {
    return !!btn.closest(".reply, .activity-replies, .replies");
}

// Baca ulang activity/id + status liked + cache di setiap panggilan
const resolvedCache = new WeakMap();

function scan() {

    const stats = {
        buttons: 0, replies: 0, liked: 0,
        noId: 0, black: 0, cached: 0, dead: 0, skipped: 0, dup: 0
    };

    const list = [];
    const seen = new Set();

    const buttons = getHeartButtons();

    stats.buttons = buttons.length;

    for (const btn of buttons) {

        if (isReplyButton(btn)) { stats.replies++; continue; }

        if (isAlreadyLiked(btn)) { stats.liked++; continue; }

        // Hasil resolve di-cache per elemen tombol supaya scan ulang tidak berat
        let res = resolvedCache.get(btn);

        if (res && !(res.container.isConnected && res.container.contains(btn))) {
            res = null;
        }

        if (!res) {

            const found = resolveActivity(btn);

            if (found) {
                res = {
                    id: found.id,
                    container: found.container,
                    user: getUserName(found.container)
                };
                resolvedCache.set(btn, res);
            }
        }

        if (!res) { stats.noId++; continue; }

        const username = res.user;

        if (username && blacklist.has(username.toLowerCase())) {
            stats.black++;
            continue;
        }

        if (likedCache.has(res.id)) { stats.cached++; continue; }
        if (skipCache.has(res.id)) { stats.dead++; continue; }
        if (sessionSkip.has(res.id)) { stats.skipped++; continue; }
        if (seen.has(res.id)) { stats.dup++; continue; }

        seen.add(res.id);

        list.push({ id: res.id, btn, user: username || "Unknown" });
    }

    return { list, stats };
}

function collect() {
    return scan().list;
}

function findLoadMore() {

    const els = document.querySelectorAll(".load-more");

    for (const el of els) {
        if (
            el.textContent.trim().toLowerCase() === "load more" &&
            el.offsetParent !== null
        ) {
            return el;
        }
    }

    return null;
}

// ===== TOKEN =====

const JWT_RE = /^eyJ[\w-]+\.[\w-]+\.[\w-]+$/;

function findJwtIn(value, depth) {

    if (typeof value === "string") {
        const s = value.replace(/^"|"$/g, "");
        return JWT_RE.test(s) ? s : null;
    }

    if (value && typeof value === "object" && depth < 3) {

        for (const k of Object.keys(value)) {
            const t = findJwtIn(value[k], depth + 1);
            if (t) return t;
        }
    }

    return null;
}

// Cari token: manual dulu, lalu scan localStorage & cookie (token AniList berupa JWT)
function scanTokenInfo() {

    try {
        const manual = localStorage.getItem(MANUAL_TOKEN_KEY);
        if (manual && manual.trim()) return { token: manual.trim(), source: "manual" };
    } catch (e) { /* ignore */ }

    try {

        for (let i = 0; i < localStorage.length; i++) {

            const key = localStorage.key(i);

            if (key === CACHE_KEY || key === SKIP_KEY || key === PENDING_KEY) continue;

            const raw = localStorage.getItem(key);

            if (!raw || raw.length < 40) continue;

            let t = findJwtIn(raw, 0);

            if (!t && (raw[0] === "{" || raw[0] === "[")) {
                try { t = findJwtIn(JSON.parse(raw), 0); } catch (e) { /* ignore */ }
            }

            if (t) return { token: t, source: "localStorage:" + key };
        }

    } catch (e) { /* ignore */ }

    try {

        for (const c of document.cookie.split(";")) {

            const idx = c.indexOf("=");

            if (idx < 0) continue;

            const name = c.slice(0, idx).trim();
            let val = c.slice(idx + 1).trim();

            try { val = decodeURIComponent(val); } catch (e) { /* biarkan apa adanya */ }

            const t = findJwtIn(val, 0);

            if (t) return { token: t, source: "cookie:" + name };
        }

    } catch (e) { /* ignore */ }

    return { token: null, source: "none" };
}

// Hasil scan di-memo 15 detik supaya 20 worker tidak scan localStorage di setiap request
let tokenMemo = null;
let tokenMemoAt = 0;

function getTokenInfo() {

    const now = Date.now();

    if (!tokenMemo || now - tokenMemoAt > 15000) {
        tokenMemo = scanTokenInfo();
        tokenMemoAt = now;
    }

    return tokenMemo;
}

function getToken() {
    return getTokenInfo().token;
}

function resetTokenState() {
    tokenMemo = null;
    workingTransport = null;
    badTransports.clear();
}

// ===== API: lapisan request =====

function parseRetryAfter(v) {
    const n = parseInt(v, 10);
    return isNaN(n) ? 0 : n;
}

// Bentuk hasil seragam. HTTP 429 SELALU ditandai rateLimited, apa pun isi body-nya
// (body 429 sering bukan JSON, dan dulu itu terbaca sebagai error biasa -> activity ter-skip)
function buildResult(httpStatus, text, retryAfter) {

    let json = null;
    let errors = [];
    let error = null;

    try {
        json = JSON.parse(text);
        errors = (json && json.errors) || [];
    } catch (e) {
        error = "parse";
        errors = [{ message: "JSON Parse Error (HTTP " + httpStatus + ")" }];
    }

    return {
        httpStatus,
        json,
        errors,
        error,
        retryAfter: retryAfter || 0,
        rateLimited: httpStatus === 429
    };
}

function failResult(kind, message) {
    return {
        httpStatus: 0,
        json: null,
        errors: [{ message }],
        error: kind,          // "network" | "timeout"
        retryAfter: 0,
        rateLimited: false
    };
}

function syntheticAuth(message) {
    return {
        httpStatus: 401,
        json: null,
        errors: [{ message, status: 401 }],
        error: null,
        retryAfter: 0,
        rateLimited: false
    };
}

// Transport 1: GM_xmlhttpRequest (tanpa Origin halaman)
function rawRequest(url, query, variables, token) {

    return new Promise(resolve => {

        const headers = {
            "content-type": "application/json",
            "accept": "application/json"
        };

        if (token) headers.Authorization = "Bearer " + token;

        let finished = false;
        let handle = null;

        const finish = result => {
            if (finished) return;
            finished = true;
            clearTimeout(guard);
            resolve(result);
        };

        // Penjaga cadangan: kalau GM tidak pernah memanggil callback apa pun
        const guard = setTimeout(() => {
            try { if (handle && handle.abort) handle.abort(); } catch (e) { /* ignore */ }
            finish(failResult("timeout", "Timeout"));
        }, REQUEST_TIMEOUT + 3000);

        try {

            handle = GM_xmlhttpRequest({
                method: "POST",
                url,
                headers,
                data: JSON.stringify({ query, variables }),
                timeout: REQUEST_TIMEOUT,

                onload: response => {

                    const m = /^retry-after:\s*(\d+)/im.exec(response.responseHeaders || "");

                    finish(buildResult(
                        response.status,
                        response.responseText,
                        m ? parseInt(m[1], 10) : 0
                    ));
                },

                onerror: () => finish(failResult("network", "Network Error")),
                ontimeout: () => finish(failResult("timeout", "Timeout")),
                onabort: () => finish(failResult("network", "Aborted"))
            });

        } catch (e) {
            finish(failResult("network", "Request failed: " + (e && e.message)));
        }
    });
}

// Transport 2: fetch dari halaman itu sendiri (same-origin, seperti yang dilakukan situsnya)
async function fetchRequest(url, query, variables, token) {

    const headers = {
        "content-type": "application/json",
        "accept": "application/json"
    };

    if (token) headers.Authorization = "Bearer " + token;

    const ctrl = typeof AbortController !== "undefined" ? new AbortController() : null;
    const timer = ctrl ? setTimeout(() => ctrl.abort(), REQUEST_TIMEOUT) : null;

    try {

        const resp = await fetch(url, {
            method: "POST",
            credentials: "include",
            headers,
            body: JSON.stringify({ query, variables }),
            signal: ctrl ? ctrl.signal : undefined
        });

        const text = await resp.text();

        return buildResult(resp.status, text, parseRetryAfter(resp.headers.get("retry-after")));

    } catch (e) {

        if (e && e.name === "AbortError") return failResult("timeout", "Timeout");

        return failResult("network", "Network Error");

    } finally {

        if (timer) clearTimeout(timer);
    }
}

function authFail(r) {

    if (r.httpStatus === 401 || r.httpStatus === 403) return true;

    return (r.errors || []).some(e =>
        /unauthenticated|unauthorized|invalid token|not logged in|must be logged in|forbidden/i.test(e.message || "") ||
        e.status === 401 || e.status === 403
    );
}

function buildAttempts(token) {

    const list = [
        { name: "page-fetch", run: (q, v) => fetchRequest(SITE_ENDPOINT, q, v, null) }
    ];

    if (token) {
        list.push({ name: "page-fetch+token", run: (q, v) => fetchRequest(SITE_ENDPOINT, q, v, token) });
        list.push({ name: "api-subdomain+token", run: (q, v) => rawRequest(API_ENDPOINT, q, v, token) });
        list.push({ name: "api-subdomain-fetch+token", run: (q, v) => fetchRequest(API_ENDPOINT, q, v, token) });
    }

    return list;
}

// Hanya ganti transport kalau request PASTI belum dieksekusi server (auth gagal / endpoint salah).
// 404 yang berisi error GraphQL (mis. "Not Found" untuk activity terhapus) BUKAN endpoint rusak.
function transportBroken(r) {

    if (authFail(r)) return true;

    if (
        (r.httpStatus === 404 || r.httpStatus === 405) &&
        !(r.json && r.json.errors && r.json.errors.length)
    ) {
        return true;
    }

    return false;
}

// Probe memakai query baca-saja (Viewer), bukan mutation toggle, jadi tidak ada risiko ter-unlike
// dan tidak ada ledakan request di awal (hanya 1 probe, dipakai bersama oleh semua worker)
async function probeTransport() {

    const token = getToken();

    let list = buildAttempts(token).filter(a => !badTransports.has(a.name));

    if (list.length === 0) {
        // Semua transport pernah gagal: reset supaya probe berikutnya mencoba dari awal
        badTransports.clear();
        return { fail: syntheticAuth("Tidak ada transport yang terautentikasi (belum login / token tidak valid)") };
    }

    let best = null;

    for (const at of list) {

        const r = await at.run(PROBE_QUERY, {});

        r.transport = at.name;

        if (r.rateLimited || (r.errors || []).some(e => e.status === 429 || /too many/i.test(e.message || ""))) {
            return { fail: r };
        }

        const viewer = r.json && r.json.data && r.json.data.Viewer;

        if (viewer && !r.error) {
            workingTransport = at.name;
            return { at };
        }

        if (!best || (best.error && !r.error)) best = r;
    }

    if (best && !best.error && best.httpStatus < 500 && !authFail(best)) {
        return { fail: syntheticAuth("Viewer kosong: belum login atau token tidak valid") };
    }

    return { fail: best };
}

async function ensureTransport() {

    if (workingTransport) {

        const at = buildAttempts(getToken()).find(a => a.name === workingTransport);

        if (at) return { at };

        workingTransport = null;
    }

    if (!probePromise) {
        probePromise = probeTransport().finally(() => { probePromise = null; });
    }

    return probePromise;
}

async function gql(query, variables) {

    let last = null;

    for (let i = 0; i < 2; i++) {

        const t = await ensureTransport();

        if (!t.at) return t.fail;

        const r = await t.at.run(query, variables);

        r.transport = t.at.name;

        if (transportBroken(r)) {

            badTransports.add(t.at.name);

            if (workingTransport === t.at.name) workingTransport = null;

            last = r;
            continue;
        }

        return r;
    }

    return last;
}

// Klasifikasi yang dipakai bersama oleh toggle dan pengecekan status
function classifyCommon(r) {

    const first = (r.errors && r.errors[0]) || {};
    const message = first.message || "";
    const status = first.status || r.httpStatus || 0;

    if (
        r.rateLimited ||
        status === 429 ||
        /too many|rate.?limit/i.test(message)
    ) {

        if (r.retryAfter) lastRetryAfter = Math.max(lastRetryAfter, r.retryAfter);

        return { kind: "ratelimit", message, status };
    }

    if (/cannot currently receive likes/i.test(message)) {
        return { kind: "cannot", message, status };
    }

    if (authFail(r)) {
        return { kind: "auth", message, status };
    }

    if ((status === 404 || r.httpStatus === 404) && /not found/i.test(message)) {
        return { kind: "notfound", message, status };
    }

    // Timeout / network / body bukan JSON / 5xx: hasilnya TIDAK jelas, jangan dianggap gagal permanen
    if (r.error || r.httpStatus >= 500 || r.httpStatus === 408) {
        return { kind: "transient", message: message || ("HTTP " + r.httpStatus), status };
    }

    return null;
}

function classifyToggle(r) {

    const c = classifyCommon(r);

    if (c) return c;

    const first = (r.errors && r.errors[0]) || {};
    const message = first.message || "";
    const status = first.status || r.httpStatus || 0;

    const liked = r.json && r.json.data && r.json.data.ToggleLike
        ? r.json.data.ToggleLike.isLiked
        : undefined;

    if (liked === true) return { kind: "liked", message, status };

    if (liked === false && (!r.errors || r.errors.length === 0)) {
        return { kind: "unliked", message, status };
    }

    return { kind: "error", message, status, errors: r.errors };
}

async function toggle(id) {

    const r = await gql(TOGGLE_MUTATION, { id, type: "ACTIVITY" });

    return classifyToggle(r);
}

// Cek status like tanpa mengubah apa pun
// kind: liked | notliked | ratelimit | auth | cannot | notfound | unknown
async function getState(id) {

    const r = await gql(STATE_QUERY, { id });

    const c = classifyCommon(r);

    if (c) {
        return { kind: c.kind === "transient" ? "unknown" : c.kind, message: c.message };
    }

    const a = r.json && r.json.data && r.json.data.Activity;

    if (a && typeof a.isLiked === "boolean") {
        return { kind: a.isLiked ? "liked" : "notliked" };
    }

    return { kind: "unknown", message: "State not readable" };
}

// Pastikan activity berakhir dalam keadaan ter-like. Berbasis status (cek dulu, baru toggle),
// jadi aman dipakai ulang setelah timeout/respons tidak jelas tanpa risiko ter-unlike.
// return: liked | ratelimit | auth | cannot | notfound | fail
async function ensureLiked(id) {

    for (let i = 0; i < 3; i++) {

        const st = await getState(id);

        if (st.kind === "liked") return "liked";

        if (
            st.kind === "ratelimit" ||
            st.kind === "auth" ||
            st.kind === "cannot" ||
            st.kind === "notfound"
        ) {
            return st.kind;
        }

        if (st.kind === "notliked") {

            const t = await toggle(id);

            if (t.kind === "liked") return "liked";

            if (
                t.kind === "ratelimit" ||
                t.kind === "auth" ||
                t.kind === "cannot" ||
                t.kind === "notfound"
            ) {
                return t.kind;
            }

            // "unliked" (status berubah di tengah jalan) / transient / error: cek ulang di putaran berikutnya
        }

        await sleep(500 * (i + 1));
    }

    return "fail";
}

function takeWaitSeconds() {

    const wait = Math.min(300, Math.max(RATE_LIMIT_WAIT, lastRetryAfter ? lastRetryAfter + 3 : 0));

    lastRetryAfter = 0;

    return wait;
}

// ===== UI ELEMENTS =====

const ICONS = {
    chevron: '<polyline points="6 9 12 15 18 9"/>',
    like: '<path d="M20.84 4.61a5.5 5.5 0 0 0-7.78 0L12 5.67l-1.06-1.06a5.5 5.5 0 0 0-7.78 7.78l1.06 1.06L12 21.23l7.78-7.78 1.06-1.06a5.5 5.5 0 0 0 0-7.78z"/>',
    auto: '<polyline points="17 1 21 5 17 9"/><path d="M3 11V9a4 4 0 0 1 4-4h14"/><polyline points="7 23 3 19 7 15"/><path d="M21 13v2a4 4 0 0 1-4 4H3"/>',
    log: '<line x1="8" y1="6" x2="21" y2="6"/><line x1="8" y1="12" x2="21" y2="12"/><line x1="8" y1="18" x2="21" y2="18"/><line x1="3" y1="6" x2="3.01" y2="6"/><line x1="3" y1="12" x2="3.01" y2="12"/><line x1="3" y1="18" x2="3.01" y2="18"/>',
    debug: '<polyline points="22 12 18 12 15 21 9 3 6 12 2 12"/>',
    blacklist: '<path d="M16 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"/><circle cx="8.5" cy="7" r="4"/><line x1="18" y1="8" x2="23" y2="13"/><line x1="23" y1="8" x2="18" y2="13"/>',
    x: '<line x1="18" y1="6" x2="6" y2="18"/><line x1="6" y1="6" x2="18" y2="18"/>',
    token: '<path d="M21 2l-2 2m-7.61 7.61a5.5 5.5 0 1 1-7.778 7.778 5.5 5.5 0 0 1 7.778-7.778zm0 0L15.5 7.5m0 0l3 3L22 7l-3-3m-3.5 3.5L19 4"/>',
    clear: '<polyline points="3 6 5 6 21 6"/><path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6m3 0V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2"/>'
};

function svgIcon(inner, size) {
    return '<svg viewBox="0 0 24 24" width="' + size + '" height="' + size + '" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' + inner + '</svg>';
}

// Item dropdown: ikon + label + hint keybind (tanpa warna latar)
function makeItem(label, icon, key) {

    const b = document.createElement("button");
    b.type = "button";
    b.className = "al-item";

    const ico = document.createElement("span");
    ico.className = "al-ico";
    ico.innerHTML = svgIcon(icon, 15);

    const lab = document.createElement("span");
    lab.className = "al-label";
    lab.textContent = label;

    const k = document.createElement("span");
    k.className = "al-key";
    k.textContent = key;

    b.appendChild(ico);
    b.appendChild(lab);
    if (key) b.appendChild(k);

    b._label = lab;

    return b;
}

function makeSep() {
    const s = document.createElement("div");
    s.className = "al-sep";
    return s;
}

const autoBtn = makeItem("Like", ICONS.like, "[");
autoBtn.id = "al-btn";

const contBtn = makeItem("Auto: OFF", ICONS.auto, "\\");
const contLabel = contBtn._label;

const logBtn = makeItem("Log", ICONS.log, "]");
const dbgBtn = makeItem("Debug", ICONS.debug, "-");
const tokenBtn = makeItem("Token", ICONS.token, "0");
const clearBtn = makeItem("Clear", ICONS.clear, "=");
const blBtn = makeItem("Blacklist", ICONS.blacklist, "");

// Trigger dropdown (gaya link navbar AniList)
const trigger = document.createElement("button");
trigger.type = "button";
trigger.className = "al-trigger";

const trigText = document.createElement("span");
trigText.textContent = "AutoLiker";

const trigChev = document.createElement("span");
trigChev.className = "al-chev";
trigChev.innerHTML = svgIcon(ICONS.chevron, 12);

trigger.appendChild(trigText);
trigger.appendChild(trigChev);

const card = document.createElement("div");
card.className = "al-card";

[autoBtn, contBtn, makeSep(), blBtn, logBtn, dbgBtn, makeSep(), tokenBtn, clearBtn].forEach(el => card.appendChild(el));

// Index untuk animasi muncul bertahap
[...card.children].forEach((el, i) => el.style.setProperty("--i", i));

const pop = document.createElement("div");
pop.className = "al-pop";
pop.appendChild(card);

const anchor = document.createElement("div");
anchor.className = "al-anchor";
anchor.appendChild(trigger);
anchor.appendChild(pop);

// Titik notifikasi di kanan trigger (warna/animasi sama dengan overlay status)
const menuDot = document.createElement("span");
menuDot.className = "al-dot";

const toolbar = document.createElement("div");
toolbar.id = "al-toolbar";
toolbar.className = "al-menu";
toolbar.appendChild(anchor);
toolbar.appendChild(menuDot);

// Hover membuka otomatis (CSS). Klik hanya untuk layar sentuh.
trigger.addEventListener("click", () => toolbar.classList.toggle("al-open"));
toolbar.addEventListener("mouseleave", () => toolbar.classList.remove("al-open"));

document.addEventListener("click", e => {
    if (!toolbar.contains(e.target)) toolbar.classList.remove("al-open");
});

// ===== BLACKLIST UI =====

// Terima username biasa, @username, atau link profil (https://anilist.co/user/Nama/)
function parseUsername(input) {

    let s = String(input || "").trim();

    const m = s.match(/user\/([^\/?#\s]+)/i);

    if (m) s = m[1];

    s = s.replace(/^@/, "").trim();

    try { s = decodeURIComponent(s); } catch (e) { /* biarkan apa adanya */ }

    return /^[A-Za-z0-9_]{1,30}$/.test(s) ? s : null;
}

const blBackdrop = document.createElement("div");
blBackdrop.className = "al-modal-backdrop";

const blModal = document.createElement("div");
blModal.className = "al-modal";
blModal.setAttribute("role", "dialog");
blModal.setAttribute("aria-label", "Blacklist");

const blHead = document.createElement("div");
blHead.className = "al-modal-head";

const blTitle = document.createElement("span");
blTitle.className = "al-modal-title";
blTitle.textContent = "Blacklist";

const blClose = document.createElement("button");
blClose.type = "button";
blClose.className = "al-modal-close";
blClose.title = "Close";
blClose.innerHTML = svgIcon(ICONS.x, 16);

blHead.appendChild(blTitle);
blHead.appendChild(blClose);

const blDesc = document.createElement("p");
blDesc.className = "al-modal-desc";
blDesc.textContent = "Activity dari user di daftar ini akan dilewati. Bisa isi beberapa username sekaligus (pisahkan dengan spasi atau koma), atau tempel link profil.";

const blForm = document.createElement("div");
blForm.className = "al-modal-form";

const blInput = document.createElement("input");
blInput.type = "text";
blInput.className = "al-input";
blInput.placeholder = "Username AniList...";
blInput.autocomplete = "off";
blInput.spellcheck = false;

const blAdd = document.createElement("button");
blAdd.type = "button";
blAdd.className = "al-add";
blAdd.textContent = "Add";

blForm.appendChild(blInput);
blForm.appendChild(blAdd);

const blMsg = document.createElement("div");
blMsg.className = "al-modal-msg";

const blList = document.createElement("div");
blList.className = "al-bl-list";

const blFoot = document.createElement("div");
blFoot.className = "al-modal-foot";

[blHead, blDesc, blForm, blMsg, blList, blFoot].forEach(el => blModal.appendChild(el));
blBackdrop.appendChild(blModal);
document.body.appendChild(blBackdrop);

function setBlMsg(text, isError) {
    blMsg.textContent = text || "";
    blMsg.classList.toggle("err", !!isError);
}

function renderBlacklist() {

    blList.textContent = "";

    const names = [...blacklist.values()].sort((a, b) =>
        a.toLowerCase().localeCompare(b.toLowerCase())
    );

    if (names.length === 0) {

        const empty = document.createElement("div");
        empty.className = "al-bl-empty";
        empty.textContent = "Belum ada user di blacklist.";
        blList.appendChild(empty);
    }

    for (const name of names) {

        const row = document.createElement("div");
        row.className = "al-bl-row";

        const link = document.createElement("a");
        link.className = "al-bl-name";
        link.href = "/user/" + encodeURIComponent(name) + "/";
        link.target = "_blank";
        link.rel = "noopener";
        link.textContent = name;

        const del = document.createElement("button");
        del.type = "button";
        del.className = "al-bl-del";
        del.title = "Remove " + name;
        del.innerHTML = svgIcon(ICONS.x, 14);
        del.addEventListener("click", () => removeUser(name));

        row.appendChild(link);
        row.appendChild(del);
        blList.appendChild(row);
    }

    blFoot.textContent = names.length + (names.length === 1 ? " user" : " users") + " blacklisted";
}

function addUsers(raw) {

    const tokens = String(raw || "").split(/[\s,;]+/).filter(Boolean);

    if (tokens.length === 0) {
        setBlMsg("Masukkan username dulu.", true);
        return false;
    }

    let added = 0;
    let dup = 0;
    let bad = 0;
    let last = "";

    for (const t of tokens) {

        const name = parseUsername(t);

        if (!name) { bad++; continue; }

        const key = name.toLowerCase();

        if (blacklist.has(key)) { dup++; continue; }

        blacklist.set(key, name);
        added++;
        last = name;
    }

    if (added) {
        saveBlacklist();
        renderBlacklist();
        log(`🚫 Blacklisted ${added === 1 ? last : added + " users"}`);
    }

    if (tokens.length === 1 && !added) {

        setBlMsg(
            bad
                ? "Username tidak valid (hanya huruf, angka, dan underscore)."
                : `${blacklist.get(parseUsername(tokens[0]).toLowerCase())} sudah ada di blacklist.`,
            true
        );

        return false;
    }

    const notes = [];

    if (dup) notes.push(`${dup} sudah ada`);
    if (bad) notes.push(`${bad} tidak valid`);

    if (added) {
        setBlMsg(
            (added === 1 ? `${last} ditambahkan` : `${added} user ditambahkan`) +
            (notes.length ? ` (${notes.join(", ")})` : "") + ".",
            false
        );
    } else {
        setBlMsg(notes.join(", ") + ".", true);
    }

    return added > 0;
}

function removeUser(name) {

    blacklist.delete(name.toLowerCase());

    saveBlacklist();
    renderBlacklist();

    setBlMsg(`${name} dihapus dari blacklist.`, false);

    log(`✅ Removed ${name} from blacklist`);
}

function openBlacklist() {

    // Muat ulang dari storage supaya sinkron kalau ada tab lain yang mengubahnya
    blacklist = loadBlacklist();

    renderBlacklist();
    setBlMsg("", false);

    toolbar.classList.remove("al-open");
    blBackdrop.classList.add("show");

    setTimeout(() => blInput.focus(), 80);
}

function closeBlacklist() {
    blBackdrop.classList.remove("show");
}

function submitBlacklist() {

    if (addUsers(blInput.value)) blInput.value = "";

    blInput.focus();
}

blBtn.addEventListener("click", openBlacklist);
blClose.addEventListener("click", closeBlacklist);
blAdd.addEventListener("click", submitBlacklist);

blInput.addEventListener("keydown", e => {

    if (e.key === "Enter") {
        e.preventDefault();
        submitBlacklist();
    }
});

blBackdrop.addEventListener("mousedown", e => {
    if (e.target === blBackdrop) closeBlacklist();
});

document.addEventListener("keydown", e => {
    if (e.key === "Escape" && blBackdrop.classList.contains("show")) closeBlacklist();
});

function mountToolbar() {

    if (toolbar.isConnected) return;

    const nav = document.querySelector(".links");

    if (nav && nav.parentNode) {

        toolbar.style = "";
        nav.parentNode.insertBefore(toolbar, nav.nextSibling);
        return;
    }

    // Navbar tidak ketemu (layout berubah): pakai toolbar melayang
    if (Date.now() - startTs > 4000 && document.body) {

        toolbar.style =
            "position:fixed;top:14px;left:20px;z-index:10000;";

        document.body.appendChild(toolbar);
    }
}

const panel = document.createElement("div");

panel.style =
    "position:fixed;bottom:20px;right:20px;width:120px;height:600px;background:rgba(0,0,0,0.88);color:#fff;font-size:7px;border-radius:8px;padding:6px;display:none;resize:both;overflow:auto;z-index:9999;";

const header = document.createElement("div");
header.textContent = "Auto Like Log";
header.style = "font-weight:bold;margin-bottom:5px;";
panel.appendChild(header);

const statusLine = document.createElement("div");
statusLine.style = "color:#fbbf24;margin-bottom:5px;";
panel.appendChild(statusLine);

const logs = document.createElement("div");
panel.appendChild(logs);

document.body.appendChild(panel);

// Log & update UI dibuffer, ditulis maksimal sekali per frame
const raf = cb => (document.hidden ? setTimeout(cb, 100) : requestAnimationFrame(cb));

const logQueue = [];
let logScheduled = false;

function flushLog() {

    logScheduled = false;

    const frag = document.createDocumentFragment();

    for (const text of logQueue.splice(0)) {
        const line = document.createElement("div");
        line.textContent = text;
        frag.appendChild(line);
    }

    logs.appendChild(frag);

    // Batasi jumlah baris supaya DOM tidak membengkak
    while (logs.childElementCount > 300) {
        logs.removeChild(logs.firstChild);
    }

    panel.scrollTop = panel.scrollHeight;
}

function log(msg) {

    logQueue.push(`[${new Date().toLocaleTimeString()}] ${msg}`);

    if (logQueue.length > 500) logQueue.splice(0, logQueue.length - 300);

    if (!logScheduled) {
        logScheduled = true;
        raf(flushLog);
    }
}

// Status overlay (pojok kanan atas, semi transparan)
const styleTag = document.createElement("style");

styleTag.textContent = `
    @keyframes al-pulse {
        0%, 100% { opacity: 1; transform: scale(1); }
        50% { opacity: 0.35; transform: scale(0.8); }
    }

    @keyframes al-spin {
        to { transform: rotate(360deg); }
    }

    .al-menu {
        position: relative;
        display: inline-flex;
        align-items: center;
        align-self: center;
        margin-left: 12px;
        font-family: inherit;
        user-select: none;
    }

    .al-anchor {
        position: relative;
        display: inline-flex;
    }

    .al-trigger {
        display: inline-flex;
        align-items: center;
        gap: 6px;
        padding: 8px 12px;
        border: 0;
        border-radius: 4px;
        background: transparent;
        color: rgb(var(--color-text, 159, 173, 189));
        font: inherit;
        font-size: 13px;
        font-weight: 600;
        cursor: pointer;
        transition: color .18s ease, background-color .18s ease;
    }

    .al-chev {
        display: inline-flex;
        transition: transform .28s cubic-bezier(.2, .8, .2, 1);
    }

    .al-anchor:hover .al-trigger,
    .al-menu.al-open .al-trigger {
        color: rgb(var(--color-blue, 61, 180, 242));
        background: rgba(159, 173, 189, .08);
    }

    .al-anchor:hover .al-chev,
    .al-menu.al-open .al-chev {
        transform: rotate(180deg);
    }

    /* padding-top = jembatan hover antara trigger dan kartu supaya menu tidak menutup di celah */
    .al-pop {
        position: absolute;
        top: 100%;
        left: 50%;
        padding-top: 8px;
        z-index: 10001;
        opacity: 0;
        visibility: hidden;
        pointer-events: none;
        transform: translate(-50%, -10px);
        transition:
            opacity .2s ease .14s,
            transform .24s cubic-bezier(.2, .8, .2, 1) .14s,
            visibility 0s linear .38s;
    }

    .al-anchor:hover .al-pop,
    .al-menu.al-open .al-pop {
        opacity: 1;
        visibility: visible;
        pointer-events: auto;
        transform: translate(-50%, 0);
        transition:
            opacity .2s ease,
            transform .26s cubic-bezier(.2, .8, .2, 1),
            visibility 0s;
    }

    .al-card {
        min-width: 214px;
        padding: 6px;
        border-radius: 6px;
        background: rgba(var(--color-foreground, 21, 31, 46), .88);
        -webkit-backdrop-filter: blur(12px);
        backdrop-filter: blur(12px);
        border: 1px solid rgba(159, 173, 189, .08);
        box-shadow: 0 14px 34px rgba(0, 0, 0, .35);
    }

    .al-item {
        appearance: none;
        display: flex;
        align-items: center;
        gap: 10px;
        width: 100%;
        padding: 8px 10px;
        border: 0;
        border-radius: 4px;
        background: transparent;
        color: rgb(var(--color-text, 159, 173, 189));
        font: inherit;
        font-size: 13px;
        font-weight: 500;
        text-align: left;
        cursor: pointer;
        opacity: 0;
        transform: translateY(-5px);
        transition:
            opacity .2s ease,
            transform .2s ease,
            background-color .16s ease,
            color .16s ease;
    }

    .al-anchor:hover .al-item,
    .al-menu.al-open .al-item {
        opacity: 1;
        transform: none;
        transition-delay: calc(var(--i, 0) * 28ms + 40ms), calc(var(--i, 0) * 28ms + 40ms), 0s, 0s;
    }

    .al-item:hover:not(:disabled) {
        background: rgba(159, 173, 189, .1);
        color: rgb(var(--color-blue, 61, 180, 242));
    }

    .al-item:active:not(:disabled) {
        background: rgba(159, 173, 189, .16);
    }

    .al-item:disabled {
        cursor: not-allowed;
    }

    .al-item:disabled > * {
        opacity: .4;
    }

    .al-item.on {
        color: rgb(var(--color-blue, 61, 180, 242));
    }

    .al-item.on .al-ico svg {
        animation: al-spin 2.4s linear infinite;
    }

    .al-ico {
        display: inline-flex;
        justify-content: center;
        width: 16px;
        transition: transform .2s cubic-bezier(.2, .8, .2, 1);
    }

    .al-item:hover:not(:disabled) .al-ico {
        transform: translateX(2px) scale(1.12);
    }

    .al-label {
        flex: 1;
    }

    .al-key {
        padding: 3px 6px;
        border-radius: 3px;
        background: rgba(159, 173, 189, .12);
        font-family: ui-monospace, Consolas, monospace;
        font-size: 10px;
        line-height: 1;
        opacity: .8;
    }

    .al-sep {
        height: 1px;
        margin: 5px 4px;
        background: rgba(159, 173, 189, .12);
    }

    .al-dot {
        flex: none;
        width: 0;
        height: 8px;
        margin-left: 0;
        border-radius: 50%;
        background: #9ca3af;
        opacity: 0;
        transition: width .2s ease, margin-left .2s ease, opacity .2s ease;
    }

    .al-dot.show {
        width: 8px;
        margin-left: 8px;
        opacity: 1;
        animation: al-pulse 1.2s infinite;
    }

    .al-modal-backdrop {
        position: fixed;
        inset: 0;
        z-index: 10050;
        display: flex;
        align-items: flex-start;
        justify-content: center;
        padding: 12vh 16px 0;
        background: rgba(6, 13, 25, .55);
        -webkit-backdrop-filter: blur(3px);
        backdrop-filter: blur(3px);
        font-family: inherit;
        opacity: 0;
        visibility: hidden;
        pointer-events: none;
        transition: opacity .2s ease, visibility 0s linear .2s;
    }

    .al-modal-backdrop.show {
        opacity: 1;
        visibility: visible;
        pointer-events: auto;
        transition: opacity .2s ease, visibility 0s;
    }

    .al-modal {
        width: 380px;
        max-width: 100%;
        padding: 16px;
        border-radius: 6px;
        background: rgba(var(--color-foreground, 21, 31, 46), .96);
        border: 1px solid rgba(159, 173, 189, .1);
        box-shadow: 0 20px 50px rgba(0, 0, 0, .45);
        color: rgb(var(--color-text, 159, 173, 189));
        transform: translateY(-14px);
        transition: transform .28s cubic-bezier(.2, .8, .2, 1);
    }

    .al-modal-backdrop.show .al-modal {
        transform: none;
    }

    .al-modal-head {
        display: flex;
        align-items: center;
        justify-content: space-between;
        margin-bottom: 6px;
    }

    .al-modal-title {
        font-size: 15px;
        font-weight: 700;
    }

    .al-modal-close,
    .al-bl-del,
    .al-add {
        appearance: none;
        border: 0;
        cursor: pointer;
        font: inherit;
        color: inherit;
    }

    .al-modal-close {
        display: inline-flex;
        padding: 6px;
        border-radius: 4px;
        background: transparent;
        transition: background-color .16s ease, color .16s ease;
    }

    .al-modal-close:hover {
        background: rgba(159, 173, 189, .1);
        color: rgb(var(--color-blue, 61, 180, 242));
    }

    .al-modal-desc {
        margin: 0 0 12px;
        font-size: 12px;
        line-height: 1.5;
        opacity: .8;
    }

    .al-modal-form {
        display: flex;
        gap: 8px;
    }

    .al-input {
        flex: 1;
        min-width: 0;
        padding: 8px 10px;
        border-radius: 4px;
        border: 1px solid rgba(159, 173, 189, .18);
        background: rgba(var(--color-background, 11, 22, 34), .8);
        color: inherit;
        font: inherit;
        font-size: 13px;
        outline: none;
        transition: border-color .16s ease;
    }

    .al-input::placeholder {
        opacity: .55;
    }

    .al-input:focus {
        border-color: rgb(var(--color-blue, 61, 180, 242));
    }

    .al-add {
        padding: 8px 14px;
        border-radius: 4px;
        background: rgba(159, 173, 189, .12);
        font-size: 13px;
        font-weight: 600;
        transition: background-color .16s ease, color .16s ease;
    }

    .al-add:hover {
        background: rgba(159, 173, 189, .2);
        color: rgb(var(--color-blue, 61, 180, 242));
    }

    .al-modal-msg {
        min-height: 16px;
        margin: 8px 0 6px;
        font-size: 12px;
    }

    .al-modal-msg.err {
        color: rgb(232, 93, 117);
    }

    .al-bl-list {
        max-height: 260px;
        overflow-y: auto;
        overscroll-behavior: contain;
        scrollbar-width: thin;
    }

    .al-bl-row {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        padding: 6px 8px;
        border-radius: 4px;
        transition: background-color .16s ease;
    }

    .al-bl-row:hover {
        background: rgba(159, 173, 189, .08);
    }

    .al-bl-name {
        color: inherit;
        font-size: 13px;
        font-weight: 500;
        text-decoration: none;
        overflow-wrap: anywhere;
        transition: color .16s ease;
    }

    .al-bl-name:hover {
        color: rgb(var(--color-blue, 61, 180, 242));
    }

    .al-bl-del {
        display: inline-flex;
        padding: 5px;
        border-radius: 4px;
        background: transparent;
        opacity: .7;
        transition: opacity .16s ease, color .16s ease, background-color .16s ease;
    }

    .al-bl-del:hover {
        opacity: 1;
        color: rgb(232, 93, 117);
        background: rgba(232, 93, 117, .12);
    }

    .al-bl-empty {
        padding: 14px 8px;
        text-align: center;
        font-size: 12px;
        opacity: .7;
    }

    .al-modal-foot {
        margin-top: 10px;
        padding-top: 10px;
        border-top: 1px solid rgba(159, 173, 189, .12);
        font-size: 11px;
        opacity: .7;
    }
`;

document.head.appendChild(styleTag);

const overlay = document.createElement("div");

overlay.style =
    "position:fixed;top:70px;right:16px;display:flex;align-items:center;gap:8px;padding:8px 14px;background:rgba(15,15,20,0.55);backdrop-filter:blur(6px);-webkit-backdrop-filter:blur(6px);color:#fff;font-size:12px;font-family:sans-serif;border-radius:999px;border:1px solid rgba(255,255,255,0.12);pointer-events:none;opacity:0;transition:opacity .25s ease;z-index:10000;";

const overlayDot = document.createElement("span");

overlayDot.style =
    "width:8px;height:8px;border-radius:50%;background:#9ca3af;animation:al-pulse 1.2s infinite;flex:none;";

const overlayText = document.createElement("span");

overlay.appendChild(overlayDot);
overlay.appendChild(overlayText);
document.body.appendChild(overlay);

const STATUS_COLORS = {
    wait:   "#fbbf24",
    resume: "#34d399",
    scroll: "#60a5fa",
    like:   "#f472b6",
    done:   "#a78bfa",
    error:  "#f87171"
};

let dotType = "like";

// Titik di kanan tombol dropdown: tampil saat ada status, auto mode, atau like manual berjalan
function refreshDot() {

    const on = !!statusLine.textContent || autoMode || !!busy;

    menuDot.classList.toggle("show", on);
    menuDot.style.background = STATUS_COLORS[dotType] || "#9ca3af";
}

setInterval(refreshDot, 400);

function setStatus(msg, type) {

    statusLine.textContent = msg;

    if (msg) dotType = type || dotType;

    refreshDot();

    if (!msg) {
        overlay.style.opacity = "0";
        return;
    }

    overlayDot.style.background = STATUS_COLORS[type] || "#9ca3af";
    overlayText.textContent = msg;
    overlay.style.opacity = "1";
}

function flashStatus(msg, type, ms) {

    setStatus(msg, type);

    setTimeout(() => {
        if (!autoMode && !busy) setStatus("");
    }, ms);
}

function setAutoMode(on) {

    autoMode = on;

    contLabel.textContent = on ? "Auto: ON" : "Auto: OFF";
    contBtn.classList.toggle("on", on);

    refreshDot();

    if (!on) setStatus("");
}

// Update tampilan tombol langsung (tanpa refresh): tambah class "liked" + count
function markLiked(btn, bumpCount) {

    if (!btn || !btn.isConnected) return;

    if (btn.classList.contains("liked")) return;

    btn.classList.add("liked");

    if (bumpCount) {

        const countEl = btn.querySelector(".count");

        if (countEl) {
            const n = parseInt(countEl.textContent.trim());
            countEl.textContent = String(isNaN(n) ? 1 : n + 1);
        }
    }
}

// ===== SAVE / UI BATCHING (supaya tidak lag) =====

let saveTimer = null;

// Simpan cache tertunda: tidak menulis seluruh Set ke localStorage di setiap like
function scheduleSave() {

    if (saveTimer) return;

    saveTimer = setTimeout(() => {
        saveTimer = null;
        saveCache();
    }, 500);
}

function flushSave() {

    if (saveTimer) {
        clearTimeout(saveTimer);
        saveTimer = null;
    }

    saveCache();
}

// likedCache hanya diisi setelah like TERKONFIRMASI
function addLiked(id) {
    countLike();
    likedCache.add(id);
    skipCache.delete(id);
    pendingRestore.delete(id);
    attempts.delete(id);
    restoreFails.delete(id);
    scheduleSave();
}

// activity yang memang tidak bisa di-like (permanen); TIDAK masuk likedCache
function addSkip(id) {
    skipCache.add(id);
    pendingRestore.delete(id);
    attempts.delete(id);
    restoreFails.delete(id);
    scheduleSave();
}

function addPending(id) {
    pendingRestore.add(id);
    scheduleSave();
}

const markQueue = [];
let markScheduled = false;

// Update class "liked" dibagi per frame (maks 20 tombol/frame)
function queueMark(btn, bump) {

    markQueue.push([btn, bump]);

    if (!markScheduled) {
        markScheduled = true;
        raf(flushMarks);
    }
}

function flushMarks() {

    const items = markQueue.splice(0, 20);

    for (const [btn, bump] of items) markLiked(btn, bump);

    if (markQueue.length > 0) {
        raf(flushMarks);
    } else {
        markScheduled = false;
    }
}

// ===== BATCH LIKE (paralel dengan batas concurrency) =====
// status: "empty" | "done" | "ratelimit" | "autherror" | "error"
async function runBatch() {

    consecutiveErrors = 0;
    transientStreak = 0;

    // Kembalikan like yang sempat ter-unlike tidak sengaja
    for (const id of [...pendingRestore]) {

        const k = await ensureLiked(id);

        if (k === "liked") {
            addLiked(id);
            log(`↩ Restored like ${id}`);
        } else if (k === "ratelimit") {
            flushSave();
            return { status: "ratelimit", success: 0, skipped: 0, suspected: false };
        } else if (k === "auth") {
            flushSave();
            return { status: "autherror", success: 0, skipped: 0 };
        } else if (k === "cannot" || k === "notfound") {
            addSkip(id);
            log(`⏭ Restore skipped ${id} (${k})`);
        } else {

            const n = (restoreFails.get(id) || 0) + 1;

            restoreFails.set(id, n);

            if (n >= MAX_ATTEMPTS) {
                pendingRestore.delete(id);
                restoreFails.delete(id);
                log(`⚠ Gave up restoring ${id}`);
            } else {
                log(`⚠ Restore failed ${id} (will retry)`);
            }
        }
    }

    flushSave();

    const all = collect();

    if (all.length === 0) {
        return { status: "empty", success: 0, skipped: 0 };
    }

    // Batasi per jendela: maksimal LIKE_LIMIT like, lalu 1 activity sebagai probe untuk cek apakah sudah kena limit
    const used = currentWindowLikes();

    let probe = false;
    let activities;

    if (used >= LIKE_LIMIT) {

        probe = true;
        activities = all.slice(0, 1);

        resetWindow();

        log(`🔎 ${used} likes done, checking the limit with 1 activity`);

    } else {

        activities = all.slice(0, LIKE_LIMIT - used);
    }

    const total = activities.length;

    log(`Found ${total} new activities.`);

    let success = 0;
    let skipped = 0;
    let done = 0;
    let next = 0;
    let stop = null;
    let lastStatus = 0;

    function setStop(status, msg, suspected) {

        if (stop) return;

        stop = { status, suspected: !!suspected };

        if (msg) log(msg);
    }

    function updateProgress() {

        const now = performance.now();

        if (now - lastStatus > 80 || done === total) {
            lastStatus = now;
            setStatus(`Liking ${done}/${total}`, "like");
        }
    }

    // Gagal tanpa kepastian: JANGAN masuk cache, coba lagi nanti; baru dilewati (sesi ini saja) setelah MAX_ATTEMPTS
    function bumpAttempt(activity, reason) {

        const n = (attempts.get(activity.id) || 0) + 1;

        attempts.set(activity.id, n);

        if (n >= MAX_ATTEMPTS) {
            sessionSkip.add(activity.id);
            skipped++;
            log(`⏭ Gave up on ${activity.id} after ${n} attempts (${reason})`);
        } else {
            log(`⚠ ${activity.id} not confirmed (${reason}), will retry (${n}/${MAX_ATTEMPTS})`);
        }
    }

    // Hasil akhir dari ensureLiked()
    function applyOutcome(activity, k, wasUnliked) {

        switch (k) {

            case "liked":

                transientStreak = 0;
                consecutiveErrors = 0;

                addLiked(activity.id);

                if (wasUnliked) {
                    skipped++;
                    queueMark(activity.btn, false);
                    log(`↩ Restored ${activity.id}`);
                } else {
                    success++;
                    queueMark(activity.btn, true);
                    log(`✔ ${activity.user} (confirmed)`);
                }

                return;

            case "ratelimit":

                if (wasUnliked) addPending(activity.id);

                setStop("ratelimit", "⛔ Rate limit reached (timeout)");
                return;

            case "auth":

                if (wasUnliked) addPending(activity.id);

                setStop("autherror", "🔒 Auth error while verifying like");
                return;

            case "cannot":
            case "notfound":

                skipped++;
                addSkip(activity.id);

                log(`⏭ Skipped ${activity.id} (${activity.user}: ${k})`);
                return;

            default: {

                // Tidak ada respons yang jelas: kalau berulang, kemungkinan besar rate limit / koneksi
                if (wasUnliked) addPending(activity.id);

                transientStreak++;

                if (transientStreak >= TRANSIENT_STREAK_LIMIT) {
                    setStop(
                        "ratelimit",
                        `⛔ ${transientStreak} requests without a clear response, assuming rate limit`,
                        true
                    );
                    return;
                }

                bumpAttempt(activity, "no clear response");
            }
        }
    }

    async function handle(activity) {

        const id = activity.id;
        const res = await toggle(id);

        switch (res.kind) {

            case "liked":

                transientStreak = 0;
                consecutiveErrors = 0;
                success++;

                addLiked(id);
                queueMark(activity.btn, true);

                log(`✔ ${activity.user}`);
                break;

            case "unliked":

                // Ternyata sudah ter-like sebelumnya, tadi malah ter-unlike -> like lagi (dikonfirmasi dulu baru di-cache)
                transientStreak = 0;
                log(`↩ ${id} was already liked, restoring`);

                applyOutcome(activity, await ensureLiked(id), true);
                break;

            case "ratelimit":

                // Tidak di-cache, tidak di-skip: akan dicoba lagi setelah timeout
                setStop("ratelimit", "⛔ Rate limit reached (timeout)");
                break;

            case "cannot":
            case "notfound":

                skipped++;
                consecutiveErrors = 0;

                addSkip(id);

                log(`⏭ Skipped ${id} (${activity.user}: ${res.kind === "cannot" ? "cannot receive likes" : "not found"})`);
                break;

            case "auth":

                setStop(
                    "autherror",
                    `🔒 Auth error: ${res.message || "not authorized"} (status ${res.status})`
                );

                if (!getToken()) {
                    log("ℹ Token tidak ditemukan. Tekan Token untuk memasukkan access token AniList.");
                }

                break;

            case "transient":

                // Timeout / network / respons rusak: toggle mungkin sudah diproses server.
                // Cek statusnya dulu (baca-saja), jangan toggle ulang buta-butaan.
                log(`⏳ ${id}: ${res.message}, verifying...`);

                applyOutcome(activity, await ensureLiked(id), false);
                break;

            default:

                consecutiveErrors++;

                log(`❌ Failed activity ${id}`);
                log(`📄 Error: ${JSON.stringify(res.errors || res.message)}`);

                bumpAttempt(activity, "error");

                if (consecutiveErrors >= MAX_CONSECUTIVE_ERRORS) {
                    setStop("error", `⛔ ${MAX_CONSECUTIVE_ERRORS} errors in a row, stopping.`);
                }
        }
    }

    async function worker() {

        while (!stop) {

            if (busy === "auto" && !autoMode) return;

            const i = next++;

            if (i >= total) return;

            try {

                await handle(activities[i]);

            } catch (e) {

                consecutiveErrors++;

                log(`💥 Unexpected error on ${activities[i].id}: ${e && e.message}`);

                bumpAttempt(activities[i], "exception");

                if (consecutiveErrors >= MAX_CONSECUTIVE_ERRORS) {
                    setStop("error", `⛔ ${MAX_CONSECUTIVE_ERRORS} errors in a row, stopping.`);
                }
            }

            done++;
            updateProgress();

            if (DELAY > 0) await sleep(DELAY);
        }
    }

    setStatus(`Liking 0/${total}`, "like");

    try {

        await Promise.all(
            Array.from({ length: Math.min(CONCURRENCY, total) }, worker)
        );

    } finally {

        flushSave();
    }

    if (stop) {

        // Kena limit: tandai jendela penuh supaya run berikutnya memulai dengan probe, bukan burst
        if (stop.status === "ratelimit") {
            windowLikes = LIKE_LIMIT;
            windowStart = Date.now();
        }

        return { status: stop.status, success, skipped, suspected: stop.suspected };
    }

    if (probe && success > 0) log("✅ Probe passed, not rate limited yet");

    log(`${success} liked | ${skipped} skipped.`);
    log(`IDs: ${likedCache.size}`);

    return { status: "done", success, skipped };
}

// ===== AUTO MODE =====

async function countdown(seconds) {

    for (let s = seconds; s > 0; s--) {

        if (!autoMode) {
            setStatus("");
            return false;
        }

        setStatus(`Waiting timeout · ${s}s`, "wait");

        await sleep(1000);
    }

    setStatus("");
    return true;
}

async function scrollAndLoad() {

    setStatus("Scrolling down...", "scroll");

    const startTime = Date.now();
    let lastLoadMore = 0;
    let lastCheck = 0;

    while (autoMode) {

        const now = Date.now();

        const lm = findLoadMore();

        if (lm && now - lastLoadMore > LOAD_MORE_COOLDOWN) {

            setStatus("Loading more...", "scroll");
            lm.click();
            lastLoadMore = now;
            log("➕ Load More clicked");

            await sleep(800);

            setStatus("Scrolling down...", "scroll");
        }

        window.scrollBy(0, SCROLL_STEP);

        if (now - lastCheck > 700) {

            lastCheck = now;

            if (collect().length > 0) {
                setStatus("");
                return true;
            }
        }

        if (now - startTime > SCROLL_MAX_WAIT) {
            setStatus("");
            return false;
        }

        await sleep(SCROLL_TICK);
    }

    setStatus("");
    return false;
}

async function autoLoop() {

    busy = "auto";
    autoBtn.disabled = true;
    suspectCycles = 0;

    log("▶ Auto mode started");

    try {

        while (autoMode) {

            const r = await runBatch();

            if (!autoMode) break;

            if (r.success > 0) suspectCycles = 0;

            if (r.status === "ratelimit") {

                if (r.suspected) {

                    suspectCycles++;

                    if (suspectCycles >= SUSPECT_CYCLES_MAX) {

                        log("⛔ Requests keep failing without any success. Cek koneksi internet / login, lalu jalankan lagi.");
                        setAutoMode(false);
                        flashStatus("Requests failing · stopped", "error", 8000);
                        break;
                    }
                }

                const wait = takeWaitSeconds();

                log(`⏸ Menunggu ${wait} detik...`);

                const ok = await countdown(wait);

                if (!ok) break;

                resetWindow();

                log("🔄 Timeout selesai, melanjutkan...");

                setStatus("Resuming...", "resume");
                await sleep(1500);

                continue;
            }

            if (r.status === "autherror") {

                log("🔒 Berhenti: tidak terautentikasi. Tekan Debug untuk detail.");
                setAutoMode(false);
                flashStatus("Auth error · see log", "error", 8000);
                break;
            }

            if (r.status === "error") {

                setAutoMode(false);
                flashStatus("Errors · see log", "error", 8000);
                break;
            }

            if (r.status === "done") continue;

            // "empty": scroll & load more
            const found = await scrollAndLoad();

            if (!autoMode) break;

            if (!found) {

                log("🏁 Tidak ada activity baru lagi. Auto mode berhenti.");
                setAutoMode(false);
                flashStatus("Finished · no new activities", "done", 5000);
                break;
            }
        }

    } catch (e) {

        log(`💥 Auto mode crashed: ${e && e.message}`);
        setAutoMode(false);
        flashStatus("Crashed · see log", "error", 8000);

    } finally {

        flushSave();

        log("⏹ Auto mode stopped");

        busy = false;
        autoBtn.disabled = false;
    }
}

// ===== DEBUG =====

function chain(el) {

    const parts = [];

    for (let i = 0; i < 5 && el && el !== document.body; i++, el = el.parentElement) {
        parts.push(el.tagName.toLowerCase() + (el.className && typeof el.className === "string" ? "." + el.className.trim().split(/\s+/).join(".") : ""));
    }

    return parts.join(" < ");
}

async function diagnose() {

    panel.style.display = "block";

    tokenMemo = null;

    const { list, stats } = scan();

    const info = getTokenInfo();

    log(
        `Hearts:${stats.buttons} reply:${stats.replies} liked:${stats.liked} noId:${stats.noId} black:${stats.black} cached:${stats.cached} dead:${stats.dead} skip:${stats.skipped} dup:${stats.dup} TODO:${list.length}`
    );

    log(
        `Token:${info.token ? "yes (" + info.source + ")" : "no"} loadMore:${findLoadMore() ? "yes" : "no"} liked:${likedCache.size} dead:${skipCache.size} pending:${pendingRestore.size}`
    );

    const sample = getHeartButtons()[0];

    const sampleChain = sample ? chain(sample) : "(no heart button found)";

    log("Sample: " + sampleChain);

    // Cek autentikasi tanpa me-like apa pun
    const viewer = await gql(PROBE_QUERY, {});

    const v = viewer && viewer.json && viewer.json.data && viewer.json.data.Viewer;

    log(
        v
            ? `API auth OK as ${v.name} via ${viewer.transport}`
            : `API auth FAIL (${viewer ? viewer.transport : "?"}): HTTP ${viewer ? viewer.httpStatus : "?"} ${JSON.stringify(viewer ? viewer.errors : "")}`
    );

    console.log("[AL-Debug]", {
        stats,
        todo: list.length,
        transport: workingTransport,
        badTransports: [...badTransports],
        tokenSource: info.source,
        sampleChain,
        viewer: viewer && viewer.json
    });
}

// ===== EVENTS =====

autoBtn.onclick = async () => {

    if (busy) return;

    busy = "manual";
    autoBtn.disabled = true;

    let r = null;

    try {

        r = await runBatch();

    } catch (e) {

        log(`💥 Error: ${e && e.message}`);

    } finally {

        setStatus("");

        busy = false;
        autoBtn.disabled = false;
    }

    if (!r) {
        alert("Terjadi error tak terduga. Cek Log.");
    } else if (r.status === "empty") {
        alert("There are no new activities to like.");
    } else if (r.status === "autherror") {
        alert("Auth error. Tekan Debug untuk detail, atau tombol Token untuk memasukkan access token AniList.");
    } else if (r.status === "error") {
        alert("Terjadi error berturut-turut. Cek Log.");
    } else if (r.status === "ratelimit") {
        alert("Kena rate limit. Tunggu sekitar 1 menit lalu coba lagi, atau pakai Auto mode yang menunggu otomatis.");
    }
};

contBtn.onclick = () => {

    if (autoMode) {
        setAutoMode(false);
        return;
    }

    if (busy) return;

    setAutoMode(true);
    autoLoop();
};

logBtn.onclick = () => {
    panel.style.display = panel.style.display === "none" ? "block" : "none";
};

dbgBtn.onclick = () => {
    diagnose();
};

tokenBtn.onclick = () => {

    const cur = localStorage.getItem(MANUAL_TOKEN_KEY) || "";

    const input = prompt(
        "Paste AniList access token (kosongkan lalu OK untuk menghapus):",
        cur
    );

    if (input === null) return;

    const t = input.trim();

    if (!t) {
        localStorage.removeItem(MANUAL_TOKEN_KEY);
        log("Manual token removed.");
    } else {
        localStorage.setItem(MANUAL_TOKEN_KEY, t);
        log("Manual token saved.");
    }

    resetTokenState();
};

clearBtn.onclick = () => {

    if (!confirm(`Delete ${likedCache.size} liked + ${skipCache.size} skipped cached activities?`)) return;

    likedCache.clear();
    skipCache.clear();
    pendingRestore.clear();
    sessionSkip.clear();
    attempts.clear();
    restoreFails.clear();

    saveSet(CACHE_KEY, likedCache, true);
    saveSet(SKIP_KEY, skipCache, true);
    saveSet(PENDING_KEY, pendingRestore, true);

    log("Cache cleared.");
    alert("Cache cleared.");
};

document.addEventListener("keydown", (e) => {

    const tag = document.activeElement?.tagName;

    if (
        tag === "INPUT" ||
        tag === "TEXTAREA" ||
        document.activeElement?.isContentEditable
    ) {
        return;
    }

    switch (e.key) {

        case "[":
            autoBtn.click();
            break;

        case "\\":
            contBtn.click();
            break;

        case "]":
            logBtn.click();
            break;

        case "-":
            dbgBtn.click();
            break;

        case "0":
            tokenBtn.click();
            break;

        case "=":
            clearBtn.click();
            break;
    }
});

window.addEventListener("beforeunload", flushSave);

// ===== MOUNT =====

log(`Cache loaded: ${likedCache.size} liked, ${skipCache.size} skipped, ${pendingRestore.size} pending`);

let mountTimer = null;

new MutationObserver(() => {

    if (toolbar.isConnected || mountTimer) return;

    mountTimer = setTimeout(() => {
        mountTimer = null;
        mountToolbar();
    }, 300);

}).observe(document.body, { childList: true, subtree: true });

mountToolbar();
setTimeout(mountToolbar, 4500);

})();
