// ==UserScript==
// @name         AniList AutoLiker by ~Shipuu
// @namespace    http://tampermonkey.net/
// @version      9.1
// @description  Auto-like AniList activities with cache, auto-continue, status overlay, and a debug tool
// @match        https://anilist.co/*
// @grant        GM_xmlhttpRequest
// @connect      anilist.co
// @connect      graphql.anilist.co
// ==/UserScript==

(function () {
'use strict';

// ===== SETTINGS =====
const BLACKLIST_USER = "Shipuu";
const DELAY = 0;                  // jeda per worker (ms); 0 = tanpa jeda
const CONCURRENCY = 20;            // jumlah request like yang jalan bersamaan
const CACHE_KEY = "al_liked_cache";

const RATE_LIMIT_WAIT = 65;        // detik (1 menit 5 detik)
const SCROLL_STEP = 90;            // px per tick
const SCROLL_TICK = 50;            // ms per tick
const SCROLL_MAX_WAIT = 20000;     // ms cari activity baru sebelum dianggap habis
const LOAD_MORE_COOLDOWN = 1500;   // ms jeda antar klik Load More
const MAX_CONSECUTIVE_ERRORS = 3;  // berhenti kalau error tak dikenal berturut-turut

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

// ===== STATE =====
let likedCache;

try {
    likedCache = new Set(JSON.parse(localStorage.getItem(CACHE_KEY) || "[]"));
} catch (e) {
    likedCache = new Set();
}

const sessionSkip = new Set();     // gagal sementara: tidak disimpan permanen
const pendingRestore = new Set();  // activity yang ter-unlike tidak sengaja, harus di-like lagi

let autoMode = false;
let busy = false;
let consecutiveErrors = 0;
let workingTransport = null;

const startTs = Date.now();

function saveCache() {
    localStorage.setItem(CACHE_KEY, JSON.stringify([...likedCache]));
}

function sleep(ms) {
    return new Promise(resolve => setTimeout(resolve, ms));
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
        noId: 0, black: 0, cached: 0, skipped: 0, dup: 0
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

        if (
            username &&
            username.toLowerCase() === BLACKLIST_USER.toLowerCase()
        ) {
            stats.black++;
            continue;
        }

        if (likedCache.has(res.id)) { stats.cached++; continue; }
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

// ===== API =====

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
function getTokenInfo() {

    try {
        const manual = localStorage.getItem(MANUAL_TOKEN_KEY);
        if (manual && manual.trim()) return { token: manual.trim(), source: "manual" };
    } catch (e) { /* ignore */ }

    try {

        for (let i = 0; i < localStorage.length; i++) {

            const key = localStorage.key(i);

            if (key === CACHE_KEY) continue;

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
            const val = decodeURIComponent(c.slice(idx + 1).trim());
            const t = findJwtIn(val, 0);

            if (t) return { token: t, source: "cookie:" + name };
        }

    } catch (e) { /* ignore */ }

    return { token: null, source: "none" };
}

function getToken() {
    return getTokenInfo().token;
}

// Transport 1: GM_xmlhttpRequest (tanpa Origin halaman)
function rawRequest(url, query, variables, token) {

    return new Promise(resolve => {

        const headers = {
            "content-type": "application/json",
            "accept": "application/json"
        };

        if (token) headers.Authorization = "Bearer " + token;

        GM_xmlhttpRequest({
            method: "POST",
            url,
            headers,
            data: JSON.stringify({ query, variables }),

            onload: response => {

                try {

                    const json = JSON.parse(response.responseText);

                    resolve({
                        httpStatus: response.status,
                        json,
                        errors: json.errors || [],
                        error: null
                    });

                } catch (err) {

                    resolve({
                        httpStatus: response.status,
                        json: null,
                        errors: [{ message: "JSON Parse Error (HTTP " + response.status + ")" }],
                        error: "parse"
                    });
                }
            },

            onerror: () => resolve({
                httpStatus: 0,
                json: null,
                errors: [{ message: "Network Error" }],
                error: "network"
            }),

            ontimeout: () => resolve({
                httpStatus: 0,
                json: null,
                errors: [{ message: "Timeout" }],
                error: "network"
            })
        });
    });
}

// Transport 2: fetch dari halaman itu sendiri (same-origin, seperti yang dilakukan situsnya)
async function fetchRequest(url, query, variables, token) {

    const headers = {
        "content-type": "application/json",
        "accept": "application/json"
    };

    if (token) headers.Authorization = "Bearer " + token;

    try {

        const resp = await fetch(url, {
            method: "POST",
            credentials: "include",
            headers,
            body: JSON.stringify({ query, variables })
        });

        const text = await resp.text();

        try {

            const json = JSON.parse(text);

            return {
                httpStatus: resp.status,
                json,
                errors: json.errors || [],
                error: null
            };

        } catch (e) {

            return {
                httpStatus: resp.status,
                json: null,
                errors: [{ message: "JSON Parse Error (HTTP " + resp.status + ")" }],
                error: "parse"
            };
        }

    } catch (e) {

        return {
            httpStatus: 0,
            json: null,
            errors: [{ message: "Network Error" }],
            error: "network"
        };
    }
}

function authFail(r) {

    if (r.httpStatus === 401 || r.httpStatus === 403) return true;

    return (r.errors || []).some(e =>
        /unauthenticated|unauthorized|invalid token|log in|forbidden/i.test(e.message || "") ||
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

// Coba transport satu per satu; yang berhasil diingat untuk request berikutnya
async function gql(query, variables) {

    const token = getToken();

    const attempts = buildAttempts(token);

    if (workingTransport) {
        attempts.sort((a, b) =>
            (a.name === workingTransport ? -1 : 0) -
            (b.name === workingTransport ? -1 : 0)
        );
    }

    let best = null;

    for (const at of attempts) {

        const r = await at.run(query, variables);

        r.transport = at.name;

        const broken =
            r.error ||
            r.httpStatus === 404 ||
            r.httpStatus === 405 ||
            authFail(r);

        if (!broken) {
            workingTransport = at.name;
            return r;
        }

        if (!best || (best.error && !r.error)) best = r;
    }

    return best;
}

function classify(r) {

    const first = (r.errors && r.errors[0]) || {};
    const message = first.message || "";
    const status = first.status || r.httpStatus || 0;

    if (
        status === 429 ||
        r.httpStatus === 429 ||
        /too many/i.test(message)
    ) {
        return { kind: "ratelimit", message, status };
    }

    if (/cannot currently receive likes/i.test(message)) {
        return { kind: "cannot", message, status };
    }

    if (authFail(r)) {
        return { kind: "auth", message, status };
    }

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

    return classify(r);
}

// ===== UI ELEMENTS =====

const BTN_STYLE =
    "margin-left:10px;padding:6px 10px;border:0;border-radius:6px;color:#fff;cursor:pointer;";

function makeBtn(text, bg) {
    const b = document.createElement("button");
    b.textContent = text;
    b.style = BTN_STYLE + "background:" + bg + ";";
    return b;
}

const toolbar = document.createElement("span");
toolbar.id = "al-toolbar";

const autoBtn = makeBtn("Like", "#e85d75");
autoBtn.id = "al-btn";

const contBtn = makeBtn("Auto: OFF", "#6b7280");
const logBtn = makeBtn("Log", "#3b82f6");
const dbgBtn = makeBtn("Debug", "#8b5cf6");
const tokenBtn = makeBtn("Token", "#0ea5e9");
const clearBtn = makeBtn("Clear", "#ef4444");

[autoBtn, contBtn, logBtn, dbgBtn, tokenBtn, clearBtn].forEach(b => toolbar.appendChild(b));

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
            "position:fixed;bottom:20px;left:20px;z-index:9999;display:flex;gap:0;";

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

function setStatus(msg, type) {

    statusLine.textContent = msg;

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

    contBtn.textContent = on ? "Auto: ON" : "Auto: OFF";
    contBtn.style = BTN_STYLE + (on ? "background:#16a34a;" : "background:#6b7280;");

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

    // Kembalikan like yang sempat ter-unlike tidak sengaja
    for (const id of [...pendingRestore]) {

        const back = await toggle(id);

        if (back.kind === "liked") {
            pendingRestore.delete(id);
            log(`↩ Restored like ${id}`);
        } else if (back.kind === "ratelimit") {
            return { status: "ratelimit", success: 0, skipped: 0 };
        } else if (back.kind === "auth") {
            return { status: "autherror", success: 0, skipped: 0 };
        } else {
            pendingRestore.delete(id);
            log(`⚠ Restore failed ${id}`);
        }
    }

    const activities = collect();

    if (activities.length === 0) {
        return { status: "empty", success: 0, skipped: 0 };
    }

    const total = activities.length;

    log(`Found ${total} new activities.`);

    let success = 0;
    let skipped = 0;
    let done = 0;
    let next = 0;
    let stop = null;
    let lastStatus = 0;

    function setStop(status, msg) {

        if (stop) return;

        stop = { status };

        if (msg) log(msg);
    }

    function updateProgress() {

        const now = performance.now();

        if (now - lastStatus > 80 || done === total) {
            lastStatus = now;
            setStatus(`Liking ${done}/${total}`, "like");
        }
    }

    async function handle(activity) {

        const res = await toggle(activity.id);

        switch (res.kind) {

            case "liked":

                success++;
                consecutiveErrors = 0;

                likedCache.add(activity.id);
                scheduleSave();

                queueMark(activity.btn, true);

                log(`✔ ${activity.user}`);
                break;

            case "unliked": {

                // Ternyata sudah ter-like sebelumnya, tadi malah ter-unlike -> like lagi
                log(`↩ ${activity.id} was already liked, restoring`);

                likedCache.add(activity.id);
                scheduleSave();

                const back = await toggle(activity.id);

                if (back.kind === "liked") {
                    skipped++;
                    queueMark(activity.btn, false);
                } else if (back.kind === "ratelimit") {
                    pendingRestore.add(activity.id);
                    setStop("ratelimit", "⛔ Rate limit reached (1 minute timeout)");
                } else {
                    log(`⚠ Could not restore like ${activity.id}: ${back.message}`);
                }

                break;
            }

            case "ratelimit":

                // Tidak di-cache: akan dicoba lagi setelah timeout
                setStop("ratelimit", "⛔ Rate limit reached (1 minute timeout)");
                break;

            case "cannot":

                skipped++;
                consecutiveErrors = 0;

                likedCache.add(activity.id);
                scheduleSave();

                log(`⏭ Skipped ${activity.id} (${activity.user} cannot receive likes)`);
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

            default:

                consecutiveErrors++;

                log(`❌ Failed activity ${activity.id}`);
                log(`📄 Error: ${JSON.stringify(res.errors || res.message)}`);

                // Tidak disimpan permanen, hanya dilewati selama sesi ini
                sessionSkip.add(activity.id);
                skipped++;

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

            await handle(activities[i]);

            done++;
            updateProgress();

            if (DELAY > 0) await sleep(DELAY);
        }
    }

    setStatus(`Liking 0/${total}`, "like");

    await Promise.all(
        Array.from({ length: Math.min(CONCURRENCY, total) }, worker)
    );

    flushSave();

    if (stop) return { status: stop.status, success, skipped };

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

    log("▶ Auto mode started");

    while (autoMode) {

        const r = await runBatch();

        if (!autoMode) break;

        if (r.status === "ratelimit") {

            const ok = await countdown(RATE_LIMIT_WAIT);

            if (!ok) break;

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

    log("⏹ Auto mode stopped");

    busy = false;
    autoBtn.disabled = false;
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

    const { list, stats } = scan();

    const info = getTokenInfo();

    log(
        `Hearts:${stats.buttons} reply:${stats.replies} liked:${stats.liked} noId:${stats.noId} black:${stats.black} cached:${stats.cached} skip:${stats.skipped} dup:${stats.dup} TODO:${list.length}`
    );

    log(
        `Token:${info.token ? "yes (" + info.source + ")" : "no"} loadMore:${findLoadMore() ? "yes" : "no"} cache:${likedCache.size}`
    );

    const sample = getHeartButtons()[0];

    const sampleChain = sample ? chain(sample) : "(no heart button found)";

    log("Sample: " + sampleChain);

    // Cek autentikasi tanpa me-like apa pun
    const viewer = await gql("query{Viewer{id name}}", {});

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

    const r = await runBatch();

    setStatus("");

    if (r.status === "empty") {
        alert("There are no new activities to like.");
    } else if (r.status === "autherror") {
        alert("Auth error. Tekan Debug untuk detail, atau tombol Token untuk memasukkan access token AniList.");
    } else if (r.status === "error") {
        alert("Terjadi error berturut-turut. Cek Log.");
    }

    busy = false;
    autoBtn.disabled = false;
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

    workingTransport = null;
};

clearBtn.onclick = () => {

    if (!confirm(`Delete ${likedCache.size} cached activities?`)) return;

    likedCache.clear();
    sessionSkip.clear();
    saveCache();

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

log(`Cache loaded: ${likedCache.size} activities`);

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
