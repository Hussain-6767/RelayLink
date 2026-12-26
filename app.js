import { initializeApp } from "https://www.gstatic.com/firebasejs/11.6.0/firebase-app.js";
import {
  GoogleAuthProvider,
  getAuth,
  onAuthStateChanged,
  signInWithPopup,
  signOut
} from "https://www.gstatic.com/firebasejs/11.6.0/firebase-auth.js";
import {
  addDoc,
  collection,
  deleteDoc,
  deleteField,
  doc,
  getDoc,
  getDocs,
  initializeFirestore,
  onSnapshot,
  persistentLocalCache,
  persistentMultipleTabManager,
  query,
  serverTimestamp,
  setDoc,
  updateDoc,
  where,
  writeBatch
} from "https://www.gstatic.com/firebasejs/11.6.0/firebase-firestore.js";
import {
  deleteObject,
  getDownloadURL,
  getStorage,
  ref,
  uploadBytes,
  uploadBytesResumable
} from "https://www.gstatic.com/firebasejs/11.6.0/firebase-storage.js";
import { getMessaging, getToken, isSupported, onMessage } from "https://www.gstatic.com/firebasejs/11.6.0/firebase-messaging.js";

// --- STORAGE KEYS ---
const LS_DEVICE_ID = "relaylink_pc_device_id";
const LS_DEVICE_NAME = "relaylink_pc_device_name";
const LS_SELECTED_GROUP_ID = "relaylink_selected_group_id";
const LS_FIREBASE_CONFIG = "relaylink_firebase_config";
const LS_THEME = "relaylink_theme";
const LS_NICKNAMES = "relaylink_local_nicknames";
const LS_PINNED_CHATS = "relaylink_pinned_chats";
const LS_MUTED_CHATS = "relaylink_muted_chats";
const LS_DRAFTS = "relaylink_drafts";
const LS_WALLPAPER = "relaylink_wallpaper";
const LS_FONT_SIZE = "relaylink_font_size";
const LS_ABOUT_STATUS = "relaylink_about_status";
const LS_SOUNDS = "relaylink_sounds_enabled";
const LS_READ_RECEIPTS = "relaylink_read_receipts";

const MEMBER_COLORS = ["#0284c7", "#059669", "#d97706", "#7c3aed", "#db2777", "#0d9488", "#ea580c"];
const QUICK_EMOJIS = [
  "😀", "😂", "🥹", "😍", "🥰", "😎", "🤩", "🤔",
  "👍", "👎", "❤️", "🔥", "🎉", "👏", "🙏", "🤝",
  "😢", "😮", "😡", "💯", "✅", "⭐", "🎤", "📷"
];
const INLINE_FILE_MAX_BYTES = 640 * 1024; // <= ~860KB base64 (under 900KB Firestore rule)

// --- LOCAL PREFS HELPERS ---
function readJsonMap(key, fallback = {}) {
  try {
    const raw = localStorage.getItem(key);
    if (!raw) return fallback;
    const parsed = JSON.parse(raw);
    return parsed && typeof parsed === "object" ? parsed : fallback;
  } catch (_) {
    return fallback;
  }
}

function writeJson(key, value) {
  try {
    localStorage.setItem(key, JSON.stringify(value));
  } catch (_) {}
}

let localNicknames = readJsonMap(LS_NICKNAMES, {});
let pinnedChatIds = new Set(Array.isArray(readJsonMap(LS_PINNED_CHATS, [])) ? readJsonMap(LS_PINNED_CHATS, []) : []);
let mutedChatIds = new Set(Array.isArray(readJsonMap(LS_MUTED_CHATS, [])) ? readJsonMap(LS_MUTED_CHATS, []) : []);
let groupDrafts = readJsonMap(LS_DRAFTS, {});
let soundsEnabled = localStorage.getItem(LS_SOUNDS) !== "false";
let readReceiptsEnabled = localStorage.getItem(LS_READ_RECEIPTS) !== "false";

function saveNicknames() { writeJson(LS_NICKNAMES, localNicknames); }
function savePinnedChats() { writeJson(LS_PINNED_CHATS, Array.from(pinnedChatIds)); }
function saveMutedChats() { writeJson(LS_MUTED_CHATS, Array.from(mutedChatIds)); }
function saveDrafts() { writeJson(LS_DRAFTS, groupDrafts); }

function getLocalNickname(groupId) {
  return String(localNicknames[groupId] || "").trim();
}

function getRealGroupTitle(group) {
  if (!group) return "Group";
  if (group.groupName && group.groupName.trim()) return group.groupName.trim();
  if (group.isGroup !== false) return `Group ${group.pairCode || ""}`.trim();
  return group.deviceA_deviceId === myDeviceId
    ? (group.deviceB_name || "Waiting")
    : (group.deviceA_name || "Host");
}

function getGroupDisplayTitle(group) {
  if (!group) return "Group";
  const nick = getLocalNickname(group.id);
  return nick || getRealGroupTitle(group);
}

// --- FIREBASE HANDLES ---
let app = null;
let auth = null;
let db = null;
let storage = null;
let activeFirebaseConfig = null;

function ensureDeviceId() {
  let id = localStorage.getItem(LS_DEVICE_ID);
  if (!id) {
    id = "web_" + crypto.randomUUID().replace(/-/g, "").slice(0, 16);
    localStorage.setItem(LS_DEVICE_ID, id);
  }
  return id;
}

const myDeviceId = ensureDeviceId();

// --- APP STATE ---
let currentUser = null;
let userGroups = [];
let activePair = null;
let selectedGroupId = localStorage.getItem(LS_SELECTED_GROUP_ID) || null;
let unsubPairs = null;
let unsubMessages = null;
const bgGroupUnsubs = new Map();
const bgGroupInitialized = new Set();
const groupLastMessages = new Map();
const groupAllMessagesCache = new Map(); // groupId -> latest messages array for Files/Starred tabs
const seenNotificationMsgIds = new Set();
let activityNotifications = [];
let baseDocTitle = document.title || "RelayLink";
let unreadTabCount = 0;
let sharedMsgAudioCtx = null;
let heartbeatTimer = null;
let fcmToken = null;

// Chat UI State
let currentMessages = [];
let messagesLoading = false;
let messagesError = null;
let lastTailMsgId = null;
let hasInitScrollForGroup = false;
let newUnreadBelowCount = 0;
let chatScrollRaf = null;
let chatSearchQuery = "";
let chatFilterMode = "all";
let searchMatchIds = [];
let searchMatchIndex = -1;
let drawerTab = "chats"; // chats | files | starred
let drawerSearchQuery = "";
let replyTarget = null;
let editingMessage = null;
let pendingPhoto = null;
let forwardSourceMsg = null;
let activeReactionMsgId = null;
let lastTypingSentMs = 0;
let typingStopTimer = null;
let uploadHideTimer = null;

// Voice Recording State
let mediaRecorder = null;
let activeMicStream = null;
let audioChunks = [];
let recordStartMs = 0;
let recordTimerHandle = null;
let isRecording = false;
let cancelRequested = false;
let activePointerId = null;
let holdHintTimeout = null;
const maxDurationSec = 60;
const currentAudio = new Audio();
let playingMessageId = null;
let playbackSpeed = 1;

// --- DOM SHORTCUT ---
const el = (id) => document.getElementById(id);

function getDeviceName() {
  return (localStorage.getItem(LS_DEVICE_NAME) || currentUser?.displayName || "Web User").trim().slice(0, 60);
}

function getAboutStatus() {
  return (localStorage.getItem(LS_ABOUT_STATUS) || "Available").trim().slice(0, 80);
}

// --- THEME, WALLPAPER & FONT SIZE ---
function applyTheme(theme) {
  const normalized = theme === "dark" ? "dark" : "light";
  document.documentElement.setAttribute("data-theme", normalized);
  localStorage.setItem(LS_THEME, normalized);
  const metaTheme = document.querySelector('meta[name="theme-color"]');
  if (metaTheme) metaTheme.setAttribute("content", normalized === "dark" ? "#202c33" : "#ffffff");
}

function applyWallpaper(wp) {
  const valid = ["classic", "mint", "ocean", "sand", "lavender", "midnight"];
  const chosen = valid.includes(wp) ? wp : "classic";
  document.documentElement.setAttribute("data-wallpaper", chosen);
  localStorage.setItem(LS_WALLPAPER, chosen);
  document.querySelectorAll(".wp-swatch").forEach((b) => {
    b.classList.toggle("active", b.dataset.wp === chosen);
  });
}

function applyFontSize(sz) {
  const valid = ["small", "normal", "large"];
  const chosen = valid.includes(sz) ? sz : "normal";
  document.documentElement.setAttribute("data-font", chosen);
  localStorage.setItem(LS_FONT_SIZE, chosen);
  document.querySelectorAll(".font-btn").forEach((b) => {
    b.classList.toggle("active", b.dataset.font === chosen);
  });
}

function toggleTheme() {
  const current = document.documentElement.getAttribute("data-theme") || "light";
  applyTheme(current === "dark" ? "light" : "dark");
}

applyTheme(localStorage.getItem(LS_THEME) || "light");
applyWallpaper(localStorage.getItem(LS_WALLPAPER) || "classic");
applyFontSize(localStorage.getItem(LS_FONT_SIZE) || "normal");

el("btn-toggle-theme").addEventListener("click", toggleTheme);
el("btn-pairing-theme").addEventListener("click", toggleTheme);

// --- TOAST (Never used on message delete) ---
function showToast(msg) {
  el("toast-text").textContent = msg;
  el("toast-banner").classList.remove("hidden");
}
el("toast-dismiss").addEventListener("click", () => el("toast-banner").classList.add("hidden"));

function switchView(name) {
  el("view-config").classList.toggle("hidden", name !== "config");
  el("view-auth").classList.toggle("hidden", name !== "auth");
  el("view-pairing").classList.toggle("hidden", name !== "pairing");
  el("view-workspace").classList.toggle("hidden", name !== "workspace");
}

function setDrawerOpen(open) {
  const drawer = el("group-drawer");
  const backdrop = el("group-drawer-backdrop");
  const toggleBtn = el("btn-toggle-groups");
  drawer.classList.toggle("open", open);
  drawer.setAttribute("aria-hidden", String(!open));
  backdrop.classList.toggle("hidden", !open);
  toggleBtn.classList.toggle("open", open);
  toggleBtn.setAttribute("aria-expanded", String(open));
  if (open) renderGroupDrawerList();
}

// --- SOUNDS, LOUD RINGTONE & VIBRATION ---
function getUnlockedAudioCtx() {
  try {
    const AudioCtx = window.AudioContext || window.webkitAudioContext;
    if (!AudioCtx) return null;
    if (!sharedMsgAudioCtx) sharedMsgAudioCtx = new AudioCtx();
    if (sharedMsgAudioCtx.state === "suspended") sharedMsgAudioCtx.resume().catch(() => {});
    return sharedMsgAudioCtx;
  } catch (_) {
    return null;
  }
}

["pointerdown", "click", "keydown"].forEach((evt) => {
  window.addEventListener(evt, () => {
    getUnlockedAudioCtx();
  }, { passive: true });
});

function vibratePattern(pattern) {
  try {
    if ("vibrate" in navigator) navigator.vibrate(pattern);
  } catch (_) {}
}

function playChirp(freq = 880, duration = 0.08, vol = 0.08) {
  if (!soundsEnabled) return;
  try {
    const ctx = getUnlockedAudioCtx();
    if (!ctx) return;
    const osc = ctx.createOscillator();
    const gain = ctx.createGain();
    osc.type = "sine";
    osc.frequency.value = freq;
    gain.gain.setValueAtTime(vol, ctx.currentTime);
    gain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + duration);
    osc.connect(gain);
    gain.connect(ctx.destination);
    osc.start();
    osc.stop(ctx.currentTime + duration);
  } catch (_) {}
}

function playMessageAlertSound() {
  vibratePattern([180, 90, 180]);
  if (!soundsEnabled) return;
  try {
    const ctx = getUnlockedAudioCtx();
    if (!ctx) return;
    const now = ctx.currentTime;
    [
      { freq: 659.25, t: 0, dur: 0.12 },
      { freq: 880, t: 0.1, dur: 0.18 }
    ].forEach(({ freq, t, dur }) => {
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = "triangle";
      osc.frequency.setValueAtTime(freq, now + t);
      gain.gain.setValueAtTime(0.24, now + t);
      gain.gain.exponentialRampToValueAtTime(0.001, now + t + dur);
      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start(now + t);
      osc.stop(now + t + dur);
    });
  } catch (_) {}
}

function updateHiddenTabTitle() {
  if (document.hidden && unreadTabCount > 0) {
    document.title = `(${unreadTabCount}) ${baseDocTitle}`;
  } else {
    document.title = baseDocTitle;
  }
}

function showBrowserMessageNotification(title, body, groupId) {
  if (!("Notification" in window) || Notification.permission !== "granted") return;
  try {
    const n = new Notification(title, {
      body: body || "New message",
      icon: "./app-icon-192.png",
      tag: `relaylink-msg-${groupId}`,
      renotify: true,
      vibrate: [200, 100, 200]
    });
    n.onclick = () => {
      try { window.focus(); } catch (_) {}
      n.close();
      if (groupId) selectGroup(groupId);
    };
  } catch (_) {}
}

// --- FORMATTERS ---
function formatDuration(ms) {
  const sec = Math.max(0, Math.floor((Number(ms) || 0) / 1000));
  return `${String(Math.floor(sec / 60)).padStart(2, "0")}:${String(sec % 60).padStart(2, "0")}`;
}

function formatFileSize(bytes) {
  const n = Number(bytes) || 0;
  if (n < 1024) return `${n} B`;
  if (n < 1024 * 1024) return `${(n / 1024).toFixed(1)} KB`;
  if (n < 1024 * 1024 * 1024) return `${(n / (1024 * 1024)).toFixed(1)} MB`;
  return `${(n / (1024 * 1024 * 1024)).toFixed(2)} GB`;
}

function getFileExt(name) {
  const clean = String(name || "").trim();
  const idx = clean.lastIndexOf(".");
  if (idx < 0 || idx === clean.length - 1) return "FILE";
  return clean.slice(idx + 1).toUpperCase().slice(0, 5);
}

function fileBadgeClass(ext) {
  const e = String(ext || "").toLowerCase();
  if (e === "apk" || e === "aab" || e === "xapk") return "apk";
  if (e === "iso" || e === "img" || e === "dmg") return "iso";
  if (["zip", "rar", "7z", "tar", "gz"].includes(e)) return "zip";
  if (e === "pdf" || e === "doc" || e === "docx" || e === "txt") return "pdf";
  if (["mp4", "mkv", "mov", "avi", "webm"].includes(e)) return "vid";
  if (["mp3", "wav", "m4a", "flac", "ogg"].includes(e)) return "aud";
  if (["exe", "msi", "bat", "cmd", "sh"].includes(e)) return "exe";
  return "";
}

function formatTimeFromTs(ts) {
  if (!ts) return "Sending...";
  const ms = typeof ts.toMillis === "function" ? ts.toMillis() : (ts.seconds ? ts.seconds * 1000 : Date.now());
  return new Date(ms).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
}

function tsSeconds(ts) {
  if (!ts) return Math.floor(Date.now() / 1000);
  if (typeof ts.seconds === "number") return ts.seconds;
  if (typeof ts.toMillis === "function") return Math.floor(ts.toMillis() / 1000);
  return Math.floor(Date.now() / 1000);
}

function formatDateLabel(ts) {
  const ms = ts ? (typeof ts.toMillis === "function" ? ts.toMillis() : ts.seconds * 1000) : Date.now();
  const d = new Date(ms);
  const now = new Date();
  const sameDay = (a, b) => a.getFullYear() === b.getFullYear() && a.getMonth() === b.getMonth() && a.getDate() === b.getDate();
  if (sameDay(d, now)) return "Today";
  const y = new Date(now);
  y.setDate(y.getDate() - 1);
  if (sameDay(d, y)) return "Yesterday";
  return d.toLocaleDateString([], { month: "short", day: "numeric", year: "numeric" });
}

function getInitials(title) {
  const parts = String(title || "").trim().split(/\s+/).filter(Boolean);
  if (parts.length >= 2) return (parts[0][0] + parts[1][0]).toUpperCase();
  if (parts.length === 1) return parts[0].slice(0, 2).toUpperCase();
  return "GP";
}

function senderColor(name) {
  let hash = 0;
  const s = String(name || "");
  for (let i = 0; i < s.length; i++) hash = ((hash << 5) - hash) + s.charCodeAt(i);
  return MEMBER_COLORS[Math.abs(hash) % MEMBER_COLORS.length];
}

// --- SAFE LINK & SEARCH HIGHLIGHT RENDERER (NO innerHTML) ---
function appendHighlightedText(container, text, query) {
  const str = String(text || "");
  const q = String(query || "").trim();
  if (!q) {
    container.appendChild(document.createTextNode(str));
    return;
  }
  const lower = str.toLowerCase();
  const qLower = q.toLowerCase();
  let start = 0;
  while (start < str.length) {
    const idx = lower.indexOf(qLower, start);
    if (idx < 0) {
      container.appendChild(document.createTextNode(str.slice(start)));
      break;
    }
    if (idx > start) {
      container.appendChild(document.createTextNode(str.slice(start, idx)));
    }
    const mark = document.createElement("mark");
    mark.className = "search-mark";
    mark.textContent = str.slice(idx, idx + q.length);
    container.appendChild(mark);
    start = idx + Math.max(1, q.length);
  }
}

function appendLinkedText(container, text, query = "") {
  const str = String(text || "");
  const urlRegex = /(https?:\/\/[^\s<>"']+)/gi;
  let lastIndex = 0;
  let match;
  while ((match = urlRegex.exec(str)) !== null) {
    if (match.index > lastIndex) {
      appendHighlightedText(container, str.slice(lastIndex, match.index), query);
    }
    const rawUrl = match[0];
    try {
      const parsed = new URL(rawUrl);
      if (parsed.protocol === "http:" || parsed.protocol === "https:") {
        const a = document.createElement("a");
        a.className = "chat-link";
        a.href = parsed.href;
        a.target = "_blank";
        a.rel = "noopener noreferrer";
        a.textContent = rawUrl;
        a.addEventListener("click", (ev) => ev.stopPropagation());
        container.appendChild(a);
      } else {
        appendHighlightedText(container, rawUrl, query);
      }
    } catch (_) {
      appendHighlightedText(container, rawUrl, query);
    }
    lastIndex = urlRegex.lastIndex;
  }
  if (lastIndex < str.length) {
    appendHighlightedText(container, str.slice(lastIndex), query);
  }
}

async function copyTextSafe(text) {
  const value = String(text || "");
  if (!value) return false;
  try {
    if (navigator.clipboard && navigator.clipboard.writeText) {
      await navigator.clipboard.writeText(value);
      return true;
    }
  } catch (_) {}
  try {
    const ta = document.createElement("textarea");
    ta.value = value;
    ta.setAttribute("readonly", "");
    ta.style.cssText = "position:fixed;left:-9999px;opacity:0;";
    document.body.appendChild(ta);
    ta.select();
    const ok = document.execCommand("copy");
    document.body.removeChild(ta);
    return ok;
  } catch (_) {
    return false;
  }
}

function getMessageSummaryText(msg) {
  if (!msg) return "";
  switch (msg.type) {
    case "voice": return `🎤 Voice (${formatDuration(msg.durationMs || 0)})`;
    case "image": return msg.text ? `📷 ${msg.text}` : "📷 Photo";
    case "file": return `📦 ${msg.fileName || "File"}`;
    case "poll": return `📊 Poll: ${msg.pollQuestion || ""}`;
    case "location": return `📍 ${msg.locationLabel || "Shared location"}`;
    default: return msg.text || "";
  }
}

function showUploadProgress(label, pct) {
  const bar = el("upload-progress-bar");
  if (uploadHideTimer) { clearTimeout(uploadHideTimer); uploadHideTimer = null; }
  bar.classList.remove("hidden");
  el("upload-progress-label").textContent = label;
  const clamped = Math.max(0, Math.min(100, Math.round(pct)));
  el("upload-progress-pct").textContent = `${clamped}%`;
  el("upload-progress-fill").style.width = `${clamped}%`;
}

function hideUploadProgress(delayMs = 500) {
  if (uploadHideTimer) clearTimeout(uploadHideTimer);
  uploadHideTimer = setTimeout(() => {
    el("upload-progress-bar").classList.add("hidden");
    el("upload-progress-fill").style.width = "0%";
  }, delayMs);
}

// --- FIREBASE CONFIG (safe normalization & fallback; never logs key values) ---
function normalizeFirebaseConfig(rawCfg) {
  if (!rawCfg || typeof rawCfg !== "object") return null;
  const cleanStr = (v) => (typeof v === "string" ? v.trim() : "");
  const projectId = cleanStr(rawCfg.projectId);
  return {
    apiKey: cleanStr(rawCfg.apiKey),
    authDomain: cleanStr(rawCfg.authDomain),
    projectId,
    databaseId: cleanStr(rawCfg.databaseId),
    storageBucket: cleanStr(rawCfg.storageBucket) || (projectId ? `${projectId}.firebasestorage.app` : ""),
    messagingSenderId: cleanStr(rawCfg.messagingSenderId),
    appId: cleanStr(rawCfg.appId),
    vapidKey: cleanStr(rawCfg.vapidKey)
  };
}

function isValidFirebaseConfig(cfg) {
  if (!cfg || typeof cfg !== "object") return false;
  return [cfg.apiKey, cfg.authDomain, cfg.projectId, cfg.databaseId].every(
    (v) => typeof v === "string" && v.trim().length > 0 && !v.includes("REPLACE_")
  );
}

function parseConfigText(raw) {
  const trimmed = String(raw || "").trim();
  if (!trimmed) return null;
  try {
    return JSON.parse(trimmed);
  } catch (_) {
    const out = {};
    ["apiKey", "authDomain", "projectId", "storageBucket", "messagingSenderId", "appId", "databaseId", "vapidKey"].forEach((k) => {
      const m = trimmed.match(new RegExp(`${k}\\s*:\\s*["']([^"']*)["']`));
      if (m) out[k] = m[1].trim();
    });
    return Object.keys(out).length ? out : null;
  }
}

async function loadFirebaseConfig() {
  // 1. Prefer privately saved browser config (localStorage)
  try {
    const saved = localStorage.getItem(LS_FIREBASE_CONFIG);
    if (saved) {
      const normalized = normalizeFirebaseConfig(JSON.parse(saved));
      if (isValidFirebaseConfig(normalized)) return normalized;
    }
  } catch (_) {}
  // 2. Fall back to optional local/deployed module (`./firebase-config.js`)
  try {
    const mod = await import("./firebase-config.js");
    const normalized = normalizeFirebaseConfig(mod?.firebaseConfig);
    if (isValidFirebaseConfig(normalized)) return normalized;
  } catch (_) {}
  return null;
}

el("cfg-json").addEventListener("input", () => {
  const parsed = parseConfigText(el("cfg-json").value);
  if (!parsed) return;
  if (parsed.apiKey) el("cfg-api-key").value = parsed.apiKey;
  if (parsed.authDomain) el("cfg-auth-domain").value = parsed.authDomain;
  if (parsed.projectId) el("cfg-project-id").value = parsed.projectId;
  if (parsed.databaseId) el("cfg-database-id").value = parsed.databaseId;
});

el("config-form").addEventListener("submit", (e) => {
  e.preventDefault();
  const extra = parseConfigText(el("cfg-json").value) || {};
  const cfg = {
    apiKey: el("cfg-api-key").value.trim(),
    authDomain: el("cfg-auth-domain").value.trim(),
    projectId: el("cfg-project-id").value.trim(),
    databaseId: el("cfg-database-id").value.trim(),
    storageBucket: extra.storageBucket || `${el("cfg-project-id").value.trim()}.firebasestorage.app`,
    messagingSenderId: extra.messagingSenderId || "",
    appId: extra.appId || "",
    vapidKey: extra.vapidKey || ""
  };
  if (!isValidFirebaseConfig(cfg)) {
    showToast("Please fill in all required Firebase fields.");
    return;
  }
  localStorage.setItem(LS_FIREBASE_CONFIG, JSON.stringify(cfg));
  bootFirebase(cfg);
});

async function bootFirebase(cfg) {
  activeFirebaseConfig = cfg;
  try {
    app = initializeApp(cfg);
    auth = getAuth(app);
    const dbId = cfg.databaseId && cfg.databaseId !== "(default)" ? cfg.databaseId : undefined;
    db = initializeFirestore(
      app,
      { localCache: persistentLocalCache({ tabManager: persistentMultipleTabManager() }) },
      dbId
    );
    storage = getStorage(app);
    onAuthStateChanged(auth, handleAuthChanged);
  } catch (err) {
    console.error("Firebase init failed", err);
    el("config-warning").classList.remove("hidden");
    showToast("Could not connect to Firebase: " + (err?.message || err));
    switchView("config");
  }
}

// --- AUTH ---
el("btn-google-signin").addEventListener("click", async () => {
  if (!auth) return;
  try {
    const provider = new GoogleAuthProvider();
    await signInWithPopup(auth, provider);
  } catch (err) {
    showToast("Sign-in failed: " + (err?.message || err));
  }
});

async function handleSignOut() {
  cleanupListeners();
  try {
    await signOut(auth);
  } catch (err) {
    showToast("Sign-out failed: " + (err?.message || err));
  }
}

el("btn-pairing-signout").addEventListener("click", handleSignOut);
el("btn-settings-signout").addEventListener("click", () => {
  el("settings-modal").classList.add("hidden");
  handleSignOut();
});

function cleanupListeners() {
  if (unsubPairs) { unsubPairs(); unsubPairs = null; }
  if (unsubMessages) { unsubMessages(); unsubMessages = null; }
  bgGroupUnsubs.forEach((u) => u());
  bgGroupUnsubs.clear();
  bgGroupInitialized.clear();
  groupLastMessages.clear();
  groupAllMessagesCache.clear();
  if (heartbeatTimer) { clearInterval(heartbeatTimer); heartbeatTimer = null; }
}

function handleAuthChanged(user) {
  currentUser = user;
  if (!user) {
    cleanupListeners();
    userGroups = [];
    activePair = null;
    currentMessages = [];
    switchView("auth");
    return;
  }
  if (!localStorage.getItem(LS_DEVICE_NAME) && user.displayName) {
    localStorage.setItem(LS_DEVICE_NAME, user.displayName.slice(0, 60));
  }
  el("pairing-device-label").textContent = `${getDeviceName()} · ${user.email || "Signed in"}`;
  subscribeUserGroups();
  startPresenceHeartbeat();
  setupFcmIfSupported();
}

async function setupFcmIfSupported() {
  try {
    if (!activeFirebaseConfig?.vapidKey || !(await isSupported())) return;
    if (Notification.permission !== "granted") return;
    const messaging = getMessaging(app);
    fcmToken = await getToken(messaging, { vapidKey: activeFirebaseConfig.vapidKey });
    onMessage(messaging, () => {});
  } catch (_) {}
}

// --- GROUPS ---
function generateGroupCode() {
  const arr = new Uint32Array(1);
  crypto.getRandomValues(arr);
  return String(1000 + (arr[0] % 9000));
}

async function allocateUniqueCode() {
  for (let i = 0; i < 12; i++) {
    const code = generateGroupCode();
    const snap = await getDoc(doc(db, "pairing_codes", code));
    if (!snap.exists()) return code;
  }
  throw new Error("Could not allocate a unique 4-digit code. Try again.");
}

function buildMemberPayload(online = true) {
  const entry = {
    name: getDeviceName(),
    deviceId: myDeviceId,
    about: getAboutStatus(),
    online: Boolean(online),
    lastSeen: serverTimestamp()
  };
  if (fcmToken) entry.fcmToken = fcmToken.slice(0, 512);
  return entry;
}

async function createGroupFlow(rawName) {
  if (!currentUser) return;
  try {
    const code = await allocateUniqueCode();
    const groupName = String(rawName || "").trim().slice(0, 60) || `Group ${code}`;
    const pairId = "group_" + crypto.randomUUID().replace(/-/g, "").slice(0, 16);
    const pairPayload = {
      pairCode: code,
      groupName,
      isGroup: true,
      disappearingHours: 0,
      members: { [currentUser.uid]: buildMemberPayload(true) },
      deviceA_id: currentUser.uid,
      deviceA_deviceId: myDeviceId,
      deviceA_name: getDeviceName(),
      deviceA_online: true,
      deviceA_lastSeen: serverTimestamp(),
      memberUids: [currentUser.uid],
      status: "paired",
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    if (fcmToken) pairPayload.deviceA_fcmToken = fcmToken.slice(0, 512);

    const codePayload = {
      pairId,
      creatorUid: currentUser.uid,
      status: "active",
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    };

    const batch = writeBatch(db);
    batch.set(doc(db, "pairs", pairId), pairPayload);
    batch.set(doc(db, "pairing_codes", code), codePayload);
    await batch.commit();

    selectedGroupId = pairId;
    localStorage.setItem(LS_SELECTED_GROUP_ID, pairId);
    el("new-group-modal").classList.add("hidden");
    showToast(`Group created! Share 4-digit code ${code}.`);
  } catch (err) {
    showToast("Create group failed: " + (err?.message || err));
  }
}

async function joinGroupFlow(rawCode) {
  if (!currentUser) return;
  const code = String(rawCode || "").trim().toUpperCase().replace(/[^A-Z0-9]/g, "");
  if (code.length < 4 || code.length > 12) {
    showToast("Enter a valid 4-digit group code.");
    return;
  }
  try {
    const codeSnap = await getDoc(doc(db, "pairing_codes", code));
    if (!codeSnap.exists()) {
      showToast(`Group code ${code} was not found.`);
      return;
    }
    const { pairId, status: codeStatus } = codeSnap.data();
    const pairRef = doc(db, "pairs", pairId);
    const pairSnap = await getDoc(pairRef);
    if (!pairSnap.exists()) {
      showToast("That group no longer exists.");
      return;
    }
    const pair = pairSnap.data();
    if (pair.status === "unpaired") {
      showToast("This group was closed.");
      return;
    }
    const members = Array.isArray(pair.memberUids) ? pair.memberUids : [];
    const updatedMembers = members.includes(currentUser.uid) ? members : [...members, currentUser.uid];
    if (updatedMembers.length > 50) {
      showToast("This group has reached the 50-member limit.");
      return;
    }

    const updates = {
      memberUids: updatedMembers,
      [`members.${currentUser.uid}`]: buildMemberPayload(true),
      status: "paired",
      updatedAt: serverTimestamp()
    };

    if (codeStatus === "waiting" && pair.status === "waiting" && !pair.isGroup) {
      updates.deviceB_id = currentUser.uid;
      updates.deviceB_deviceId = myDeviceId;
      updates.deviceB_name = getDeviceName();
      updates.deviceB_online = true;
      updates.deviceB_lastSeen = serverTimestamp();
      if (fcmToken) updates.deviceB_fcmToken = fcmToken.slice(0, 512);
      const batch = writeBatch(db);
      batch.update(pairRef, updates);
      batch.update(doc(db, "pairing_codes", code), {
        status: "claimed",
        claimedBy: currentUser.uid,
        updatedAt: serverTimestamp()
      });
      await batch.commit();
    } else {
      await updateDoc(pairRef, updates);
    }

    selectedGroupId = pairId;
    localStorage.setItem(LS_SELECTED_GROUP_ID, pairId);
    el("new-group-modal").classList.add("hidden");
    el("input-join-code").value = "";
    el("modal-join-code").value = "";
  } catch (err) {
    showToast("Join failed: " + (err?.message || err));
  }
}

el("btn-create-code").addEventListener("click", () => createGroupFlow(el("input-group-name").value));
el("btn-join-code").addEventListener("click", () => joinGroupFlow(el("input-join-code").value));
el("btn-modal-create-group").addEventListener("click", () => {
  createGroupFlow(el("modal-group-name").value);
  el("modal-group-name").value = "";
});
el("btn-modal-join-group").addEventListener("click", () => joinGroupFlow(el("modal-join-code").value));

el("btn-taskbar-new-group").addEventListener("click", () => {
  setDrawerOpen(false);
  el("new-group-modal").classList.remove("hidden");
});
el("btn-settings-new-group").addEventListener("click", () => {
  el("settings-modal").classList.add("hidden");
  el("new-group-modal").classList.remove("hidden");
});
el("btn-close-new-group").addEventListener("click", () => el("new-group-modal").classList.add("hidden"));

function subscribeUserGroups() {
  if (unsubPairs) unsubPairs();
  const q = query(collection(db, "pairs"), where("memberUids", "array-contains", currentUser.uid));
  unsubPairs = onSnapshot(q, (snap) => {
    const groups = [];
    snap.forEach((d) => {
      const data = d.data();
      if (data.status !== "unpaired") {
        groups.push({ id: d.id, ...data });
      }
    });
    groups.sort((a, b) => tsSeconds(b.updatedAt || b.createdAt) - tsSeconds(a.updatedAt || a.createdAt));
    userGroups = groups;

    syncBgGroupListeners(groups);

    if (groups.length === 0) {
      activePair = null;
      if (unsubMessages) { unsubMessages(); unsubMessages = null; }
      switchView("pairing");
      return;
    }

    const picked = groups.find((g) => g.id === selectedGroupId) || groups.find((g) => g.status === "paired") || groups[0];
    const changed = !activePair || activePair.id !== picked.id;
    activePair = picked;
    selectedGroupId = picked.id;
    localStorage.setItem(LS_SELECTED_GROUP_ID, picked.id);

    switchView("workspace");
    renderPinnedBanner();
    renderDisappearingBanner();
    renderTypingIndicator();
    renderGroupDrawerList();

    if (changed) {
      loadDraftForActiveGroup();
      subscribeActiveMessages(picked.id);
    }
  }, (err) => {
    showToast("Error syncing groups: " + (err?.message || err));
  });
}

function selectGroup(groupId) {
  if (!groupId) return;
  saveDraftForCurrentGroup();
  const target = userGroups.find((g) => g.id === groupId);
  if (!target) return;
  if (activePair && activePair.id === groupId) {
    setDrawerOpen(false);
    return;
  }
  stopVoicePlayback();
  clearReplyAndEdit();
  clearPendingPhoto();
  activePair = target;
  selectedGroupId = groupId;
  localStorage.setItem(LS_SELECTED_GROUP_ID, groupId);
  loadDraftForActiveGroup();
  renderPinnedBanner();
  renderDisappearingBanner();
  renderTypingIndicator();
  renderGroupDrawerList();
  subscribeActiveMessages(groupId);
  setDrawerOpen(false);
}

// --- BACKGROUND GROUP LISTENERS (Notifications + Drawer Previews & Tabs) ---
function syncBgGroupListeners(groups) {
  const valid = new Set(groups.map((g) => g.id));
  for (const [gid, unsub] of bgGroupUnsubs.entries()) {
    if (!valid.has(gid)) {
      unsub();
      bgGroupUnsubs.delete(gid);
      bgGroupInitialized.delete(gid);
      groupLastMessages.delete(gid);
      groupAllMessagesCache.delete(gid);
    }
  }
  groups.slice(0, 15).forEach((grp) => {
    if (bgGroupUnsubs.has(grp.id)) return;
    const unsub = onSnapshot(collection(db, "pairs", grp.id, "messages"), (snap) => {
      const list = [];
      snap.forEach((d) => list.push({ id: d.id, ...d.data() }));
      list.sort((a, b) => tsSeconds(a.timestamp) - tsSeconds(b.timestamp));
      groupAllMessagesCache.set(grp.id, list);
      if (list.length > 0) groupLastMessages.set(grp.id, list[list.length - 1]);
      else groupLastMessages.delete(grp.id);

      const initialized = bgGroupInitialized.has(grp.id);
      const isMuted = mutedChatIds.has(grp.id);
      const gTitle = getGroupDisplayTitle(grp);

      if (!initialized) {
        bgGroupInitialized.add(grp.id);
        list.forEach((m) => {
          if (m.senderDeviceId !== myDeviceId && !m.read && !seenNotificationMsgIds.has(m.id)) {
            seenNotificationMsgIds.add(m.id);
            activityNotifications.unshift({
              id: m.id,
              groupId: grp.id,
              groupTitle: gTitle,
              senderName: m.senderName || "Member",
              preview: getMessageSummaryText(m),
              tsSec: tsSeconds(m.timestamp),
              unread: true
            });
          }
        });
      } else {
        list.forEach((m) => {
          if (m.senderDeviceId !== myDeviceId && !seenNotificationMsgIds.has(m.id)) {
            seenNotificationMsgIds.add(m.id);
            if (!isMuted) {
              activityNotifications.unshift({
                id: m.id,
                groupId: grp.id,
                groupTitle: gTitle,
                senderName: m.senderName || "Member",
                preview: getMessageSummaryText(m),
                tsSec: tsSeconds(m.timestamp),
                unread: true
              });
              playMessageAlertSound();
              if (document.hidden) {
                unreadTabCount += 1;
                updateHiddenTabTitle();
              }
              if (grp.id !== activePair?.id || document.hidden) {
                showBrowserMessageNotification(
                  `${m.senderName || "Member"} · ${gTitle}`,
                  getMessageSummaryText(m),
                  grp.id
                );
              }
            }
          }
        });
      }
      if (activityNotifications.length > 60) activityNotifications = activityNotifications.slice(0, 60);
      renderNotificationsUi();
      renderGroupDrawerList();
    }, () => {});
    bgGroupUnsubs.set(grp.id, unsub);
  });
}

// --- NOTIFICATIONS ---
function renderNotificationsUi() {
  const unread = activityNotifications.filter((n) => n.unread).length;
  const badge = el("notif-badge");
  badge.textContent = unread > 99 ? "99+" : String(unread);
  badge.classList.toggle("hidden", unread === 0);
  el("modal-notif-count").textContent = String(activityNotifications.length);

  const list = el("notifications-list");
  list.textContent = "";
  if (activityNotifications.length === 0) {
    const p = document.createElement("p");
    p.className = "muted small";
    p.style.cssText = "text-align:center;padding:1.25rem 0;";
    p.textContent = "No incoming message notifications yet.";
    list.appendChild(p);
    return;
  }

  activityNotifications.forEach((n) => {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "notif-item" + (n.unread ? " unread" : "");
    const top = document.createElement("div");
    top.className = "notif-item-top";
    const who = document.createElement("span");
    const grpObj = userGroups.find((g) => g.id === n.groupId);
    who.textContent = `${n.senderName} · ${grpObj ? getGroupDisplayTitle(grpObj) : n.groupTitle}`;
    const tm = document.createElement("span");
    tm.className = "muted small";
    tm.textContent = new Date((n.tsSec || 0) * 1000).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
    top.append(who, tm);
    const body = document.createElement("span");
    body.className = "notif-item-preview";
    body.textContent = n.preview;
    btn.append(top, body);
    btn.addEventListener("click", () => {
      n.unread = false;
      el("notifications-modal").classList.add("hidden");
      selectGroup(n.groupId);
      renderNotificationsUi();
    });
    list.appendChild(btn);
  });
}

el("btn-open-notifications").addEventListener("click", () => {
  activityNotifications.forEach((n) => { n.unread = false; });
  renderNotificationsUi();
  el("notifications-modal").classList.remove("hidden");
});
el("btn-close-notifications").addEventListener("click", () => el("notifications-modal").classList.add("hidden"));
el("btn-clear-notifications").addEventListener("click", () => {
  activityNotifications = [];
  renderNotificationsUi();
});

// --- DRAWER (CHATS / FILES / STARRED) ---
el("btn-toggle-groups").addEventListener("click", () => {
  const isOpen = el("group-drawer").classList.contains("open");
  setDrawerOpen(!isOpen);
});
el("btn-close-drawer").addEventListener("click", () => setDrawerOpen(false));
el("group-drawer-backdrop").addEventListener("click", () => setDrawerOpen(false));

el("drawer-search-input").addEventListener("input", (e) => {
  drawerSearchQuery = e.target.value.trim().toLowerCase();
  renderGroupDrawerList();
});

document.querySelectorAll(".drawer-tab").forEach((btn) => {
  btn.addEventListener("click", () => {
    drawerTab = btn.dataset.tab || "chats";
    document.querySelectorAll(".drawer-tab").forEach((t) => t.classList.toggle("active", t === btn));
    renderGroupDrawerList();
  });
});

function renderGroupDrawerList() {
  const container = el("group-taskbar-list");
  el("drawer-group-count").textContent = String(userGroups.length);
  container.textContent = "";

  if (drawerTab !== "chats") {
    const typeFilter = drawerTab === "files" ? "file" : "starred";
    const items = [];
    userGroups.forEach((grp) => {
      const msgs = groupAllMessagesCache.get(grp.id) || [];
      msgs.forEach((m) => {
        if (m.type === "call") return;
        if (typeFilter === "starred" && m.saved) items.push({ grp, msg: m });
        else if (typeFilter === "file" && m.type === "file") items.push({ grp, msg: m });
      });
    });
    items.sort((a, b) => tsSeconds(b.msg.timestamp) - tsSeconds(a.msg.timestamp));
    const filtered = drawerSearchQuery
      ? items.filter(({ grp, msg }) =>
          `${getGroupDisplayTitle(grp)} ${msg.senderName} ${msg.fileName || ""} ${msg.text || ""}`.toLowerCase().includes(drawerSearchQuery)
        )
      : items;

    if (filtered.length === 0) {
      const p = document.createElement("p");
      p.className = "muted small";
      p.style.cssText = "text-align:center;padding:1.25rem 0.5rem;";
      p.textContent = `No ${drawerTab} yet across your groups.`;
      container.appendChild(p);
      return;
    }

    filtered.slice(0, 60).forEach(({ grp, msg }) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "drawer-group-item";
      const info = document.createElement("div");
      info.className = "drawer-group-info";
      const top = document.createElement("div");
      top.className = "drawer-title-row";
      const nameEl = document.createElement("span");
      nameEl.className = "drawer-group-name";
      nameEl.textContent = getGroupDisplayTitle(grp);
      const timeEl = document.createElement("span");
      timeEl.className = "drawer-time";
      timeEl.textContent = formatTimeFromTs(msg.timestamp);
      top.append(nameEl, timeEl);
      const sub = document.createElement("span");
      sub.className = "drawer-group-sub";
      sub.textContent = `${msg.senderName || "Member"}: ${getMessageSummaryText(msg)}`;
      info.append(top, sub);
      btn.appendChild(info);
      btn.addEventListener("click", () => {
        selectGroup(grp.id);
        setTimeout(() => scrollToMessageId(msg.id), 250);
      });
      container.appendChild(btn);
    });
    return;
  }

  // CHATS TAB (pinned first, then latest activity)
  let list = [...userGroups];
  if (drawerSearchQuery) {
    list = list.filter((g) => {
      const disp = getGroupDisplayTitle(g).toLowerCase();
      const real = getRealGroupTitle(g).toLowerCase();
      const code = String(g.pairCode || "").toLowerCase();
      return disp.includes(drawerSearchQuery) || real.includes(drawerSearchQuery) || code.includes(drawerSearchQuery);
    });
  }
  list.sort((a, b) => {
    const ap = pinnedChatIds.has(a.id) ? 1 : 0;
    const bp = pinnedChatIds.has(b.id) ? 1 : 0;
    if (ap !== bp) return bp - ap;
    const ta = tsSeconds(groupLastMessages.get(a.id)?.timestamp || a.updatedAt || a.createdAt);
    const tb = tsSeconds(groupLastMessages.get(b.id)?.timestamp || b.updatedAt || b.createdAt);
    return tb - ta;
  });

  list.forEach((grp) => {
    const selected = grp.id === activePair?.id;
    const title = getGroupDisplayTitle(grp);
    const hasNick = Boolean(getLocalNickname(grp.id));
    const lastMsg = groupLastMessages.get(grp.id);
    const unread = activityNotifications.filter((n) => n.groupId === grp.id && n.unread).length;
    const onlineCount = Object.entries(grp.members || {}).filter(
      ([uid, m]) => uid !== currentUser?.uid && m?.online === true
    ).length;

    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "drawer-group-item" + (selected ? " active" : "");

    const avatar = document.createElement("div");
    avatar.className = "drawer-avatar";
    avatar.textContent = getInitials(title);
    if (onlineCount > 0) {
      const dot = document.createElement("span");
      dot.className = "drawer-online-dot";
      avatar.appendChild(dot);
    }

    const info = document.createElement("div");
    info.className = "drawer-group-info";

    const top = document.createElement("div");
    top.className = "drawer-title-row";
    const nameEl = document.createElement("span");
    nameEl.className = "drawer-group-name";
    nameEl.textContent = (pinnedChatIds.has(grp.id) ? "📌 " : "") + title + (mutedChatIds.has(grp.id) ? " 🔇" : "");
    if (hasNick) {
      const badge = document.createElement("span");
      badge.className = "drawer-nick-badge";
      badge.textContent = "nick";
      nameEl.appendChild(badge);
    }
    const timeEl = document.createElement("span");
    timeEl.className = "drawer-time" + (unread > 0 ? " unread" : "");
    timeEl.textContent = lastMsg?.timestamp ? formatTimeFromTs(lastMsg.timestamp) : (grp.pairCode || "");
    top.append(nameEl, timeEl);

    const previewRow = document.createElement("div");
    previewRow.className = "drawer-preview-row";
    const sub = document.createElement("span");
    sub.className = "drawer-group-sub";
    const draft = groupDrafts[grp.id];
    const typers = getActiveTypers(grp);
    if (typers.length > 0) {
      sub.classList.add("drawer-typing");
      sub.textContent = `${typers[0]} is typing...`;
    } else if (draft && !selected) {
      sub.textContent = `Draft: ${draft}`;
      sub.style.color = "var(--accent-strong)";
    } else if (lastMsg) {
      const pfx = lastMsg.senderDeviceId === myDeviceId ? "You: " : `${lastMsg.senderName || "Member"}: `;
      sub.textContent = pfx + getMessageSummaryText(lastMsg);
    } else {
      sub.textContent = `${(grp.memberUids || []).length || 1} members · ${onlineCount} online`;
    }
    previewRow.appendChild(sub);
    if (unread > 0) {
      const pill = document.createElement("span");
      pill.className = "drawer-unread-pill";
      pill.textContent = unread > 99 ? "99+" : String(unread);
      previewRow.appendChild(pill);
    }

    info.append(top, previewRow);
    btn.append(avatar, info);
    btn.addEventListener("click", () => selectGroup(grp.id));
    container.appendChild(btn);
  });
}

// --- PRESENCE & TYPING ---
function getActiveTypers(pair) {
  if (!pair?.typing || !currentUser) return [];
  const now = Date.now();
  return Object.entries(pair.typing)
    .filter(([uid, v]) => uid !== currentUser.uid && Number(v?.untilMs || 0) > now)
    .map(([, v]) => String(v?.name || "Someone"));
}

function renderTypingIndicator() {
  const bar = el("typing-indicator-bar");
  const typers = getActiveTypers(activePair);
  if (typers.length === 0) {
    bar.classList.add("hidden");
    return;
  }
  el("typing-indicator-text").textContent = typers.length === 1
    ? `${typers[0]} is typing...`
    : `${typers.slice(0, 2).join(", ")} are typing...`;
  bar.classList.remove("hidden");
}
setInterval(renderTypingIndicator, 1500);

async function sendTypingState(isTyping) {
  if (!activePair || !currentUser) return;
  try {
    await updateDoc(doc(db, "pairs", activePair.id), {
      [`typing.${currentUser.uid}`]: isTyping
        ? { name: getDeviceName(), untilMs: Date.now() + 4500 }
        : deleteField(),
      updatedAt: serverTimestamp()
    });
  } catch (_) {}
}

function handleComposerTyping(text) {
  if (editingMessage) return;
  if (typingStopTimer) clearTimeout(typingStopTimer);
  if (text.trim()) {
    const now = Date.now();
    if (now - lastTypingSentMs > 2200) {
      lastTypingSentMs = now;
      sendTypingState(true);
    }
    typingStopTimer = setTimeout(() => {
      lastTypingSentMs = 0;
      sendTypingState(false);
    }, 3200);
  } else if (lastTypingSentMs > 0) {
    lastTypingSentMs = 0;
    sendTypingState(false);
  }
}

async function updateOwnPresence(online) {
  if (!activePair || !currentUser) return;
  try {
    const updates = {
      [`members.${currentUser.uid}`]: buildMemberPayload(online),
      updatedAt: serverTimestamp()
    };
    if (activePair.deviceA_id === currentUser.uid) {
      updates.deviceA_name = getDeviceName();
      updates.deviceA_online = Boolean(online);
      updates.deviceA_lastSeen = serverTimestamp();
    } else if (activePair.deviceB_id === currentUser.uid) {
      updates.deviceB_name = getDeviceName();
      updates.deviceB_online = Boolean(online);
      updates.deviceB_lastSeen = serverTimestamp();
    }
    await updateDoc(doc(db, "pairs", activePair.id), updates);
  } catch (_) {}
}

function startPresenceHeartbeat() {
  if (heartbeatTimer) clearInterval(heartbeatTimer);
  heartbeatTimer = setInterval(() => {
    if (!document.hidden) updateOwnPresence(true);
  }, 25000);
}
document.addEventListener("visibilitychange", () => {
  updateOwnPresence(!document.hidden);
  if (!document.hidden) {
    unreadTabCount = 0;
    document.title = baseDocTitle;
  }
});

// --- DRAFTS ---
function saveDraftForCurrentGroup() {
  if (!activePair || editingMessage) return;
  const val = el("chat-input").value.trim();
  if (val) groupDrafts[activePair.id] = val;
  else delete groupDrafts[activePair.id];
  saveDrafts();
}

function loadDraftForActiveGroup() {
  if (!activePair) return;
  el("chat-input").value = groupDrafts[activePair.id] || "";
  autoResizeChatInput();
  updateComposerSendVisibility();
}

// --- PINNED MESSAGE & DISAPPEARING BANNER ---
function renderPinnedBanner() {
  const bar = el("pinned-message-bar");
  const pin = activePair?.pinnedMessage;
  if (!pin || !pin.id) {
    bar.classList.add("hidden");
    return;
  }
  el("pinned-sender").textContent = `Pinned · ${pin.senderName || "Member"}`;
  el("pinned-preview").textContent = pin.preview || "";
  bar.classList.remove("hidden");
}

function renderDisappearingBanner() {
  const badge = el("disappearing-badge");
  const hrs = Number(activePair?.disappearingHours || 0);
  if (!hrs) {
    badge.classList.add("hidden");
    return;
  }
  const label = hrs === 24 ? "24 hours" : hrs === 168 ? "7 days" : "30 days";
  badge.textContent = `⏱ Disappearing messages: older than ${label} hidden`;
  badge.classList.remove("hidden");
}

el("btn-jump-pinned").addEventListener("click", () => {
  const id = activePair?.pinnedMessage?.id;
  if (id) scrollToMessageId(id);
});
el("btn-unpin-message").addEventListener("click", async () => {
  if (!activePair) return;
  try {
    await updateDoc(doc(db, "pairs", activePair.id), {
      pinnedMessage: deleteField(),
      updatedAt: serverTimestamp()
    });
  } catch (err) {
    showToast("Could not unpin message.");
  }
});

// --- MESSAGES STREAM ---
function subscribeActiveMessages(pairId) {
  if (unsubMessages) unsubMessages();
  messagesLoading = true;
  messagesError = null;
  lastTailMsgId = null;
  hasInitScrollForGroup = false;
  newUnreadBelowCount = 0;
  updateScrollBottomButton();
  renderChatFeed();

  unsubMessages = onSnapshot(collection(db, "pairs", pairId, "messages"), (snap) => {
    const msgs = [];
    snap.forEach((d) => msgs.push({ id: d.id, ...d.data() }));
    msgs.sort((a, b) => tsSeconds(a.timestamp) - tsSeconds(b.timestamp));
    messagesLoading = false;
    messagesError = null;
    currentMessages = msgs;
    renderChatFeed();
    if (readReceiptsEnabled) markIncomingMessagesRead(pairId, msgs);
  }, (err) => {
    messagesLoading = false;
    messagesError = err?.message || "Could not sync messages.";
    renderChatFeed();
  });
}

async function markIncomingMessagesRead(pairId, msgs) {
  const unread = msgs.filter((m) => m.senderDeviceId !== myDeviceId && !m.read);
  if (unread.length === 0) return;
  try {
    const batch = writeBatch(db);
    unread.slice(0, 100).forEach((m) => {
      batch.update(doc(db, "pairs", pairId, "messages", m.id), {
        delivered: true,
        read: true,
        updatedAt: serverTimestamp()
      });
    });
    await batch.commit();
  } catch (_) {}
}

function getVisibleMessages() {
  const hrs = Number(activePair?.disappearingHours || 0);
  const cutoffSec = hrs > 0 ? Math.floor(Date.now() / 1000) - hrs * 3600 : 0;
  const q = chatSearchQuery.trim().toLowerCase();

  return currentMessages.filter((m) => {
    if (m.type === "call") return false;
    if (cutoffSec > 0 && m.timestamp && tsSeconds(m.timestamp) < cutoffSec) return false;
    if (chatFilterMode === "starred" && !m.saved) return false;
    if (chatFilterMode === "image" && m.type !== "image") return false;
    if (chatFilterMode === "file" && m.type !== "file") return false;
    if (chatFilterMode === "voice" && m.type !== "voice") return false;
    if (chatFilterMode === "poll" && m.type !== "poll") return false;
    if (q) {
      const hay = `${m.senderName || ""} ${m.text || ""} ${m.fileName || ""} ${m.pollQuestion || ""} ${m.locationLabel || ""}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });
}

function updateScrollBottomButton() {
  const list = el("chat-list");
  const btn = el("btn-scroll-bottom");
  const badge = el("scroll-bottom-badge");
  if (!list || !btn || !badge) return;
  const dist = list.scrollHeight - list.scrollTop - list.clientHeight;
  const hide = dist < 160;
  btn.classList.toggle("hidden", hide);
  if (hide && newUnreadBelowCount > 0) {
    newUnreadBelowCount = 0;
  }
  btn.classList.toggle("has-unread", newUnreadBelowCount > 0);
  badge.classList.toggle("hidden", newUnreadBelowCount <= 0);
  badge.textContent = newUnreadBelowCount > 99 ? "99+" : String(newUnreadBelowCount);
}

function buildSkeletonFeedNode() {
  const wrap = document.createElement("div");
  wrap.className = "chat-skeleton-wrap";
  const pill = document.createElement("div");
  pill.className = "skeleton-date-pill";
  wrap.appendChild(pill);
  [
    { mine: false, w: "220px", h: "46px" },
    { mine: false, w: "154px", h: "38px" },
    { mine: true, w: "240px", h: "52px" },
    { mine: false, w: "196px", h: "44px" },
    { mine: true, w: "170px", h: "40px" }
  ].forEach((s) => {
    const row = document.createElement("div");
    row.className = "skeleton-row" + (s.mine ? " mine" : "");
    const b = document.createElement("div");
    b.className = "skeleton-bubble";
    b.style.width = s.w;
    b.style.height = s.h;
    row.appendChild(b);
    wrap.appendChild(row);
  });
  return wrap;
}

function renderChatFeed() {
  const listEl = el("chat-list");
  const nearBottom = listEl.scrollHeight - listEl.scrollTop - listEl.clientHeight < 160;

  if (messagesLoading) {
    listEl.textContent = "";
    listEl.appendChild(buildSkeletonFeedNode());
    return;
  }

  if (messagesError) {
    listEl.textContent = "";
    const card = document.createElement("div");
    card.className = "error-chat-card";
    const ic = document.createElement("div");
    ic.className = "error-chat-icon";
    ic.textContent = "!";
    const title = document.createElement("strong");
    title.textContent = "Unable to sync messages";
    const msg = document.createElement("p");
    msg.className = "small muted";
    msg.textContent = messagesError;
    const retry = document.createElement("button");
    retry.type = "button";
    retry.className = "btn-primary btn-sm";
    retry.textContent = "Retry";
    retry.addEventListener("click", () => {
      if (activePair) subscribeActiveMessages(activePair.id);
    });
    card.append(ic, title, msg, retry);
    listEl.appendChild(card);
    return;
  }

  const visible = getVisibleMessages();
  searchMatchIds = visible.map((m) => m.id);
  if (chatSearchQuery || chatFilterMode !== "all") {
    el("chat-search-count").textContent = `${visible.length}`;
  } else {
    el("chat-search-count").textContent = "";
  }

  listEl.textContent = "";

  if (visible.length === 0) {
    const card = document.createElement("div");
    card.className = "empty-chat-card";
    const ic = document.createElement("div");
    ic.className = "empty-chat-icon";
    ic.textContent = currentMessages.length > 0 ? "🔎" : "💬";
    const title = document.createElement("strong");
    title.textContent = currentMessages.length > 0 ? "No matching messages" : "Say hello!";
    const sub = document.createElement("p");
    sub.className = "small muted";
    sub.textContent = currentMessages.length > 0
      ? "Try clearing your search or switching the filter chip above."
      : "Your private group chat is live and synced in real time.";
    card.append(ic, title, sub);
    if (currentMessages.length === 0) {
      const tips = document.createElement("div");
      tips.className = "empty-tips-row";
      ["Reply, react & pin", "Attach APK / ISO", "Shift+Enter for newline"].forEach((t) => {
        const pill = document.createElement("span");
        pill.className = "empty-tip-pill";
        pill.textContent = t;
        tips.appendChild(pill);
      });
      card.appendChild(tips);
    }
    listEl.appendChild(card);
    return;
  }

  const frag = document.createDocumentFragment();
  let lastDate = "";
  let lastSenderKey = "";

  visible.forEach((msg, idx) => {
    const dLabel = formatDateLabel(msg.timestamp);
    if (dLabel !== lastDate) {
      lastDate = dLabel;
      lastSenderKey = "";
      const pill = document.createElement("div");
      pill.className = "date-pill";
      pill.textContent = dLabel;
      frag.appendChild(pill);
    }

    const senderKey = `${msg.senderId}_${msg.senderDeviceId}`;
    const isFirst = senderKey !== lastSenderKey;
    const nextMsg = visible[idx + 1];
    const nextSenderKey = nextMsg ? `${nextMsg.senderId}_${nextMsg.senderDeviceId}` : "";
    const nextDate = nextMsg ? formatDateLabel(nextMsg.timestamp) : "";
    const isLast = !nextMsg || nextSenderKey !== senderKey || nextDate !== dLabel;
    lastSenderKey = senderKey;

    frag.appendChild(buildMessageRow(msg, isFirst, isLast));
  });

  listEl.appendChild(frag);

  const tail = visible[visible.length - 1];
  if (!hasInitScrollForGroup) {
    hasInitScrollForGroup = true;
    lastTailMsgId = tail.id;
    newUnreadBelowCount = 0;
    listEl.scrollTop = listEl.scrollHeight;
  } else if (tail.id !== lastTailMsgId) {
    const prevIdx = lastTailMsgId ? visible.findIndex((m) => m.id === lastTailMsgId) : -1;
    const delta = prevIdx >= 0 ? Math.max(1, visible.length - 1 - prevIdx) : 1;
    lastTailMsgId = tail.id;
    if (nearBottom || tail.senderDeviceId === myDeviceId) {
      newUnreadBelowCount = 0;
      listEl.scrollTop = listEl.scrollHeight;
    } else {
      newUnreadBelowCount += delta;
    }
  } else if (nearBottom) {
    listEl.scrollTop = listEl.scrollHeight;
  }
  updateScrollBottomButton();
}

function buildMessageRow(msg, isFirst, isLast = true) {
  const isMine = msg.senderDeviceId === myDeviceId;
  const row = document.createElement("div");
  row.className = "bubble-row" + (isMine ? " mine" : "") + (!isFirst ? " grouped" : "") + (isLast ? " last-in-group" : "");
  row.dataset.msgId = msg.id;

  const bubble = document.createElement("div");
  bubble.className = "bubble" + (isFirst ? " has-tail" : "") + (msg.type === "voice" ? " voice-bubble" : "");

  // Double-click bubble to quick ❤️ react
  bubble.addEventListener("dblclick", (e) => {
    if (e.target.closest("button, a, input")) return;
    toggleReaction(msg, "❤️");
  });

  if (msg.forwarded) {
    const f = document.createElement("span");
    f.className = "forwarded-tag";
    f.textContent = "↪ Forwarded";
    bubble.appendChild(f);
  }

  if (!isMine && isFirst) {
    const sn = document.createElement("span");
    sn.className = "sender-name";
    sn.style.color = senderColor(msg.senderName);
    sn.textContent = msg.senderName || "Member";
    bubble.appendChild(sn);
  }

  if (msg.replyTo && msg.replyTo.id) {
    const rq = document.createElement("button");
    rq.type = "button";
    rq.className = "reply-quote-box";
    const rSender = document.createElement("span");
    rSender.className = "reply-quote-sender";
    rSender.textContent = msg.replyTo.senderName || "Member";
    const rText = document.createElement("span");
    rText.className = "reply-quote-text";
    rText.textContent = msg.replyTo.preview || "";
    rq.append(rSender, rText);
    rq.addEventListener("click", () => scrollToMessageId(msg.replyTo.id));
    bubble.appendChild(rq);
  }

  // Body by type
  if (msg.type === "voice") {
    bubble.appendChild(buildVoicePlayer(msg));
  } else if (msg.type === "image") {
    bubble.appendChild(buildImageBody(msg));
  } else if (msg.type === "file") {
    bubble.appendChild(buildFileCard(msg));
  } else if (msg.type === "poll") {
    bubble.appendChild(buildPollCard(msg));
  } else if (msg.type === "location") {
    bubble.appendChild(buildLocationCard(msg));
  } else {
    const txt = document.createElement("div");
    txt.className = "bubble-text";
    appendLinkedText(txt, msg.text || "", chatSearchQuery);
    bubble.appendChild(txt);
  }

  // Reactions strip
  const reactionCounts = {};
  Object.values(msg.reactions || {}).forEach((em) => {
    if (em) reactionCounts[em] = (reactionCounts[em] || 0) + 1;
  });
  const rEntries = Object.entries(reactionCounts);
  if (rEntries.length > 0) {
    const strip = document.createElement("div");
    strip.className = "reactions-strip";
    rEntries.forEach(([em, count]) => {
      const chip = document.createElement("button");
      chip.type = "button";
      const mine = msg.reactions?.[currentUser?.uid] === em;
      chip.className = "reaction-chip" + (mine ? " mine" : "");
      chip.textContent = count > 1 ? `${em} ${count}` : em;
      chip.addEventListener("click", () => toggleReaction(msg, em));
      strip.appendChild(chip);
    });
    bubble.appendChild(strip);
  }

  // Footer
  const footer = document.createElement("div");
  footer.className = "bubble-footer";

  const meta = document.createElement("div");
  meta.className = "bubble-meta";
  const tm = document.createElement("span");
  tm.textContent = formatTimeFromTs(msg.timestamp);
  meta.appendChild(tm);
  if (msg.edited) {
    const ed = document.createElement("span");
    ed.className = "edited-tag";
    ed.textContent = "edited";
    meta.appendChild(ed);
  }
  if (msg.saved) {
    const st = document.createElement("span");
    st.className = "star-badge";
    st.textContent = "★";
    meta.appendChild(st);
  }
  if (isMine) {
    const tick = document.createElement("span");
    tick.className = msg.read ? "tick-read" : "tick-sent";
    tick.textContent = msg.read ? "✓✓" : msg.delivered ? "✓✓" : "✓";
    meta.appendChild(tick);
  }

  const actions = document.createElement("div");
  actions.className = "bubble-actions";

  const mkAct = (label, title, cls, onClick) => {
    const b = document.createElement("button");
    b.type = "button";
    b.className = `msg-action-btn ${cls || ""}`;
    b.title = title;
    b.setAttribute("aria-label", title);
    b.textContent = label;
    b.addEventListener("click", (e) => { e.stopPropagation(); onClick(b); });
    return b;
  };

  actions.appendChild(mkAct("☺", "React", "", (btn) => openReactionPicker(msg.id, btn)));
  actions.appendChild(mkAct("↩", "Reply", "", () => startReply(msg)));
  actions.appendChild(mkAct("⧉", "Copy", "", async () => {
    const clip = (msg.text && msg.text.trim()) ? msg.text : getMessageSummaryText(msg);
    const ok = await copyTextSafe(clip);
    showToast(ok ? "Copied" : "Copy failed.");
  }));
  actions.appendChild(mkAct(msg.saved ? "★" : "☆", msg.saved ? "Unstar" : "Star", msg.saved ? "starred" : "", () => toggleStar(msg)));
  actions.appendChild(mkAct("📌", "Pin message", "", () => pinMessage(msg)));
  actions.appendChild(mkAct("↪", "Forward", "", () => openForwardModal(msg)));
  if (msg.type === "text" && msg.senderId === currentUser?.uid) {
    actions.appendChild(mkAct("✎", "Edit", "", () => startEdit(msg)));
  }
  actions.appendChild(mkAct("ⓘ", "Message info", "", () => openMessageInfo(msg)));
  actions.appendChild(mkAct("🗑", "Delete", "msg-delete-btn", () => deleteMessageSilent(msg)));

  footer.append(meta, actions);
  bubble.appendChild(footer);
  row.appendChild(bubble);
  return row;
}

function buildVoicePlayer(msg) {
  const wrap = document.createElement("div");
  wrap.className = "vm-player-row";
  const playBtn = document.createElement("button");
  playBtn.type = "button";
  playBtn.className = "vm-play-btn";
  const isThisPlaying = playingMessageId === msg.id && !currentAudio.paused;
  playBtn.textContent = isThisPlaying ? "❚❚" : "▶";
  playBtn.addEventListener("click", () => togglePlayVoice(msg));

  const waveWrap = document.createElement("div");
  waveWrap.className = "vm-wave-wrap";
  const wave = document.createElement("div");
  wave.className = "vm-waveform";
  for (let i = 0; i < 22; i++) {
    const bar = document.createElement("div");
    bar.className = "vm-wave-bar";
    const h = 25 + ((Math.abs((msg.id.charCodeAt(i % msg.id.length) * (i + 3)) % 75)));
    bar.style.height = `${h}%`;
    wave.appendChild(bar);
  }
  const timeRow = document.createElement("div");
  timeRow.className = "vm-time-row";
  const durSpan = document.createElement("span");
  durSpan.textContent = formatDuration(msg.durationMs || 0);
  timeRow.appendChild(durSpan);
  waveWrap.append(wave, timeRow);

  const spdBtn = document.createElement("button");
  spdBtn.type = "button";
  spdBtn.className = "vm-speed-btn";
  spdBtn.textContent = `${playbackSpeed}x`;
  spdBtn.addEventListener("click", () => {
    playbackSpeed = playbackSpeed === 1 ? 1.5 : playbackSpeed === 1.5 ? 2 : 1;
    currentAudio.playbackRate = playbackSpeed;
    renderChatFeed();
  });

  wrap.append(playBtn, waveWrap, spdBtn);
  return wrap;
}

function buildImageBody(msg) {
  const box = document.createElement("div");
  const imgWrap = document.createElement("div");
  imgWrap.className = "chat-photo-wrap";
  const img = document.createElement("img");
  img.className = "chat-photo-img";
  const src = msg.imageData
    ? (msg.imageData.startsWith("data:") ? msg.imageData : `data:${msg.mimeType || "image/jpeg"};base64,${msg.imageData}`)
    : (msg.imageUrl || "");
  img.src = src;
  img.alt = msg.text || "Shared photo";
  img.loading = "lazy";
  imgWrap.appendChild(img);
  imgWrap.addEventListener("click", () => {
    el("lightbox-image").src = src;
    el("lightbox-download").href = src;
    el("lightbox-sender").textContent = msg.senderName || "Member";
    el("lightbox-time").textContent = formatTimeFromTs(msg.timestamp);
    const cap = el("lightbox-caption");
    if (msg.text) { cap.textContent = msg.text; cap.classList.remove("hidden"); }
    else cap.classList.add("hidden");
    el("lightbox-modal").classList.remove("hidden");
  });
  box.appendChild(imgWrap);
  if (msg.text) {
    const cap = document.createElement("div");
    cap.className = "bubble-text";
    cap.style.marginTop = "0.25rem";
    appendLinkedText(cap, msg.text, chatSearchQuery);
    box.appendChild(cap);
  }
  return box;
}

function buildFileCard(msg) {
  const card = document.createElement("div");
  card.className = "file-card";
  const ext = getFileExt(msg.fileName);
  const badge = document.createElement("div");
  badge.className = `file-ext-badge ${fileBadgeClass(ext)}`;
  badge.textContent = ext;

  const meta = document.createElement("div");
  meta.className = "file-meta";
  const nm = document.createElement("span");
  nm.className = "file-name";
  nm.textContent = msg.fileName || "Attachment";
  const sub = document.createElement("span");
  sub.className = "file-sub";
  sub.textContent = `${formatFileSize(msg.fileSize)} · ${msg.mimeType || "file"}`;
  meta.append(nm, sub);

  const dl = document.createElement("a");
  dl.className = "file-dl-btn";
  dl.textContent = "Download";
  dl.download = msg.fileName || "download";
  if (msg.fileUrl) {
    dl.href = msg.fileUrl;
    dl.target = "_blank";
    dl.rel = "noopener noreferrer";
  } else if (msg.fileData) {
    dl.href = msg.fileData.startsWith("data:")
      ? msg.fileData
      : `data:${msg.mimeType || "application/octet-stream"};base64,${msg.fileData}`;
  }
  card.append(badge, meta, dl);
  return card;
}

function buildPollCard(msg) {
  const card = document.createElement("div");
  card.className = "poll-card";
  const q = document.createElement("div");
  q.className = "poll-question";
  q.textContent = msg.pollQuestion || "Poll";
  card.appendChild(q);

  const options = Array.isArray(msg.pollOptions) ? msg.pollOptions : [];
  const votesMap = msg.votes && typeof msg.votes === "object" ? msg.votes : {};
  const myVotes = Array.isArray(votesMap[currentUser?.uid]) ? votesMap[currentUser.uid] : [];

  const counts = options.map((_, i) =>
    Object.values(votesMap).filter((arr) => Array.isArray(arr) && arr.includes(i)).length
  );
  const totalVoters = Object.values(votesMap).filter((arr) => Array.isArray(arr) && arr.length > 0).length;

  options.forEach((optText, idx) => {
    const btn = document.createElement("button");
    btn.type = "button";
    const isVoted = myVotes.includes(idx);
    btn.className = "poll-option-btn" + (isVoted ? " voted" : "");
    const pct = totalVoters > 0 ? Math.round((counts[idx] / totalVoters) * 100) : 0;

    const fill = document.createElement("span");
    fill.className = "poll-fill-bar";
    fill.style.width = `${pct}%`;
    const lbl = document.createElement("span");
    lbl.className = "poll-option-label";
    lbl.textContent = `${isVoted ? "✓ " : ""}${String(optText || "")}`;
    const cnt = document.createElement("span");
    cnt.className = "poll-option-count";
    cnt.textContent = `${counts[idx]}`;
    btn.append(fill, lbl, cnt);
    btn.addEventListener("click", () => voteOnPoll(msg, idx));
    card.appendChild(btn);
  });

  const foot = document.createElement("span");
  foot.className = "file-sub";
  foot.textContent = `${totalVoters} vote${totalVoters === 1 ? "" : "s"}${msg.pollMultiSelect ? " · Multiple choice" : ""}`;
  card.appendChild(foot);
  return card;
}

function buildLocationCard(msg) {
  const lat = Number(msg.latitude || 0).toFixed(5);
  const lng = Number(msg.longitude || 0).toFixed(5);
  const a = document.createElement("a");
  a.className = "location-card";
  a.href = `https://www.google.com/maps?q=${encodeURIComponent(`${lat},${lng}`)}`;
  a.target = "_blank";
  a.rel = "noopener noreferrer";
  const pin = document.createElement("span");
  pin.className = "location-pin";
  pin.textContent = "📍";
  const info = document.createElement("div");
  info.className = "file-meta";
  const lbl = document.createElement("span");
  lbl.className = "file-name";
  lbl.textContent = msg.locationLabel || "Shared Location";
  const coords = document.createElement("span");
  coords.className = "file-sub mono";
  coords.textContent = `${lat}, ${lng}`;
  info.append(lbl, coords);
  a.append(pin, info);
  return a;
}

function scrollToMessageId(msgId) {
  const node = el("chat-list").querySelector(`[data-msg-id="${CSS.escape(msgId)}"]`);
  if (!node) return;
  node.scrollIntoView({ behavior: "smooth", block: "center" });
  const bubble = node.querySelector(".bubble");
  if (bubble) {
    bubble.classList.add("bubble-highlight");
    setTimeout(() => bubble.classList.remove("bubble-highlight"), 1400);
  }
}

el("chat-list").addEventListener("scroll", () => {
  if (chatScrollRaf) return;
  chatScrollRaf = requestAnimationFrame(() => {
    chatScrollRaf = null;
    updateScrollBottomButton();
  });
}, { passive: true });
el("btn-scroll-bottom").addEventListener("click", () => {
  const list = el("chat-list");
  newUnreadBelowCount = 0;
  list.scrollTo({ top: list.scrollHeight, behavior: "smooth" });
  updateScrollBottomButton();
});

// --- MESSAGE ACTIONS ---
function openReactionPicker(msgId, anchorBtn) {
  activeReactionMsgId = msgId;
  const picker = el("reaction-picker");
  picker.classList.remove("hidden");
  const rect = anchorBtn.getBoundingClientRect();
  picker.style.top = `${Math.max(12, rect.top - 52)}px`;
  picker.style.left = `${Math.max(12, Math.min(window.innerWidth - 280, rect.left - 80))}px`;
}

document.querySelectorAll("#reaction-picker button").forEach((b) => {
  b.addEventListener("click", () => {
    const msg = currentMessages.find((m) => m.id === activeReactionMsgId);
    if (msg) toggleReaction(msg, b.dataset.emoji);
    el("reaction-picker").classList.add("hidden");
    activeReactionMsgId = null;
  });
});

document.addEventListener("click", (e) => {
  if (!e.target.closest("#reaction-picker") && !e.target.closest(".msg-action-btn")) {
    el("reaction-picker").classList.add("hidden");
  }
  if (!e.target.closest("#attach-menu-popup") && !e.target.closest("#btn-open-attach")) {
    el("attach-menu-popup").classList.add("hidden");
  }
  if (!e.target.closest("#emoji-picker-popup") && !e.target.closest("#btn-open-emoji")) {
    el("emoji-picker-popup").classList.add("hidden");
  }
});

async function toggleReaction(msg, emoji) {
  if (!activePair || !currentUser) return;
  const mine = msg.reactions?.[currentUser.uid];
  try {
    await updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
      [`reactions.${currentUser.uid}`]: mine === emoji ? deleteField() : emoji,
      updatedAt: serverTimestamp()
    });
  } catch (err) {
    showToast("Reaction failed: " + (err?.message || err));
  }
}

async function toggleStar(msg) {
  if (!activePair) return;
  try {
    await updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
      saved: !msg.saved,
      updatedAt: serverTimestamp()
    });
  } catch (_) {}
}

async function pinMessage(msg) {
  if (!activePair) return;
  try {
    await updateDoc(doc(db, "pairs", activePair.id), {
      pinnedMessage: {
        id: msg.id,
        senderName: (msg.senderName || "Member").slice(0, 60),
        type: msg.type || "text",
        preview: getMessageSummaryText(msg).slice(0, 200),
        pinnedBy: getDeviceName().slice(0, 60),
        pinnedAtMs: Date.now()
      },
      updatedAt: serverTimestamp()
    });
  } catch (err) {
    showToast("Pin failed: " + (err?.message || err));
  }
}

async function deleteMessageSilent(msg) {
  if (!activePair) return;
  if (playingMessageId === msg.id) stopVoicePlayback();
  try {
    if (msg.storagePath) {
      await deleteObject(ref(storage, msg.storagePath)).catch(() => {});
    }
    await deleteDoc(doc(db, "pairs", activePair.id, "messages", msg.id));
    // Intentionally silent: no toast notification on message delete
  } catch (err) {
    showToast("Delete failed: " + (err?.message || err));
  }
}

function openMessageInfo(msg) {
  const body = el("msg-info-body");
  body.textContent = "";
  const lines = [
    `Sender: ${msg.senderName || "Member"}`,
    `Type: ${msg.type || "text"}`,
    `Sent: ${msg.timestamp ? new Date(tsSeconds(msg.timestamp) * 1000).toLocaleString() : "Sending..."}`,
    `Status: ${msg.read ? "Read" : msg.delivered ? "Delivered" : "Sent"}`,
    msg.edited ? "Edited: Yes" : "",
    msg.saved ? "Starred: Yes" : "",
    msg.type === "file" ? `File: ${msg.fileName || ""} (${formatFileSize(msg.fileSize)})` : ""
  ].filter(Boolean);
  lines.forEach((l) => {
    const p = document.createElement("p");
    p.textContent = l;
    body.appendChild(p);
  });
  el("msg-info-modal").classList.remove("hidden");
}
el("btn-close-msg-info").addEventListener("click", () => el("msg-info-modal").classList.add("hidden"));

// --- REPLY, EDIT & FORWARD ---
function startReply(msg) {
  editingMessage = null;
  replyTarget = {
    id: msg.id,
    senderName: (msg.senderName || "Member").slice(0, 60),
    type: msg.type || "text",
    preview: getMessageSummaryText(msg).slice(0, 200)
  };
  el("context-title").textContent = `Replying to ${replyTarget.senderName}`;
  el("context-preview").textContent = replyTarget.preview;
  el("composer-context-bar").classList.remove("hidden");
  el("chat-input").focus();
}

function startEdit(msg) {
  replyTarget = null;
  editingMessage = { id: msg.id, text: msg.text || "" };
  el("context-title").textContent = "Editing message";
  el("context-preview").textContent = msg.text || "";
  el("composer-context-bar").classList.remove("hidden");
  el("chat-input").value = msg.text || "";
  autoResizeChatInput();
  updateComposerSendVisibility();
  el("chat-input").focus();
}

function clearReplyAndEdit() {
  replyTarget = null;
  editingMessage = null;
  el("composer-context-bar").classList.add("hidden");
}
el("btn-cancel-context").addEventListener("click", () => {
  if (editingMessage) el("chat-input").value = "";
  clearReplyAndEdit();
  autoResizeChatInput();
  updateComposerSendVisibility();
});

function openForwardModal(msg) {
  forwardSourceMsg = msg;
  const list = el("forward-group-list");
  list.textContent = "";
  userGroups.forEach((grp) => {
    const b = document.createElement("button");
    b.type = "button";
    b.className = "notif-item";
    const t = document.createElement("strong");
    t.textContent = getGroupDisplayTitle(grp);
    const s = document.createElement("span");
    s.className = "small muted";
    s.textContent = `${(grp.memberUids || []).length || 1} members`;
    b.append(t, s);
    b.addEventListener("click", () => forwardToGroup(grp));
    list.appendChild(b);
  });
  el("forward-modal").classList.remove("hidden");
}
el("btn-close-forward").addEventListener("click", () => el("forward-modal").classList.add("hidden"));

async function forwardToGroup(targetGrp) {
  const src = forwardSourceMsg;
  forwardSourceMsg = null;
  el("forward-modal").classList.add("hidden");
  if (!src || !currentUser) return;
  const members = Array.isArray(targetGrp.memberUids) && targetGrp.memberUids.includes(currentUser.uid)
    ? targetGrp.memberUids
    : [...(targetGrp.memberUids || []), currentUser.uid];
  const payload = {
    senderId: currentUser.uid,
    senderDeviceId: myDeviceId,
    senderName: getDeviceName(),
    memberUids: members,
    type: src.type || "text",
    forwarded: true,
    delivered: false,
    read: false,
    saved: false,
    timestamp: serverTimestamp(),
    updatedAt: serverTimestamp()
  };
  if (src.type === "voice") {
    payload.durationMs = src.durationMs || 0;
    payload.mimeType = src.mimeType || "audio/webm";
    if (src.audioData) payload.audioData = src.audioData;
    if (src.audioUrl && src.storagePath) { payload.audioUrl = src.audioUrl; payload.storagePath = src.storagePath; }
  } else if (src.type === "image") {
    payload.mimeType = src.mimeType || "image/jpeg";
    if (src.imageData) payload.imageData = src.imageData;
    if (src.imageUrl && src.storagePath) { payload.imageUrl = src.imageUrl; payload.storagePath = src.storagePath; }
    if (src.text) payload.text = src.text;
  } else if (src.type === "file") {
    payload.fileName = src.fileName || "file";
    payload.fileSize = src.fileSize || 0;
    payload.mimeType = src.mimeType || "application/octet-stream";
    if (src.fileData) payload.fileData = src.fileData;
    if (src.fileUrl && src.storagePath) { payload.fileUrl = src.fileUrl; payload.storagePath = src.storagePath; }
  } else if (src.type === "location") {
    payload.latitude = src.latitude;
    payload.longitude = src.longitude;
    if (src.locationLabel) payload.locationLabel = src.locationLabel;
  } else if (src.type === "poll") {
    payload.pollQuestion = src.pollQuestion;
    payload.pollOptions = src.pollOptions;
    payload.pollMultiSelect = Boolean(src.pollMultiSelect);
  } else {
    payload.text = src.text || "";
  }
  try {
    await addDoc(collection(db, "pairs", targetGrp.id, "messages"), payload);
    showToast(`Forwarded to ${getGroupDisplayTitle(targetGrp)}.`);
  } catch (err) {
    showToast("Forward failed: " + (err?.message || err));
  }
}

// --- COMPOSER, EMOJI, ATTACH, SEND ---
function autoResizeChatInput() {
  const inp = el("chat-input");
  if (!inp) return;
  inp.style.height = "auto";
  inp.style.height = `${Math.min(inp.scrollHeight, 132)}px`;
  const countEl = el("chat-char-count");
  if (countEl) {
    const len = inp.value.length;
    countEl.classList.toggle("hidden", len < 1700);
    countEl.classList.toggle("limit-near", len >= 1950);
    countEl.textContent = `${len} / 2000`;
  }
}

function updateComposerSendVisibility() {
  const hasContent = el("chat-input").value.trim().length > 0 || Boolean(pendingPhoto);
  el("btn-send-text").classList.toggle("hidden", !hasContent);
}

el("chat-input").addEventListener("input", (e) => {
  autoResizeChatInput();
  updateComposerSendVisibility();
  handleComposerTyping(e.target.value);
  saveDraftForCurrentGroup();
});

el("chat-input").addEventListener("keydown", (e) => {
  if (e.key === "Enter" && !e.shiftKey && !e.isComposing) {
    e.preventDefault();
    el("chat-form").requestSubmit();
  }
});

const emojiGrid = el("emoji-grid");
QUICK_EMOJIS.forEach((em) => {
  const b = document.createElement("button");
  b.type = "button";
  b.className = "emoji-btn";
  b.textContent = em;
  b.addEventListener("click", () => {
    const inp = el("chat-input");
    inp.value = (inp.value + em).slice(0, 2000);
    autoResizeChatInput();
    updateComposerSendVisibility();
    inp.focus();
  });
  emojiGrid.appendChild(b);
});

el("btn-open-emoji").addEventListener("click", () => {
  el("attach-menu-popup").classList.add("hidden");
  el("emoji-picker-popup").classList.toggle("hidden");
});
el("btn-open-attach").addEventListener("click", () => {
  el("emoji-picker-popup").classList.add("hidden");
  el("attach-menu-popup").classList.toggle("hidden");
});

el("btn-attach-photo").addEventListener("click", () => {
  el("attach-menu-popup").classList.add("hidden");
  el("photo-file-input").click();
});
el("btn-attach-any-file").addEventListener("click", () => {
  el("attach-menu-popup").classList.add("hidden");
  el("any-file-input").click();
});
el("btn-open-poll-modal").addEventListener("click", () => {
  el("attach-menu-popup").classList.add("hidden");
  openCreatePollModal();
});
el("btn-share-location").addEventListener("click", () => {
  el("attach-menu-popup").classList.add("hidden");
  shareCurrentLocation();
});

el("photo-file-input").addEventListener("change", (e) => {
  const file = e.target.files?.[0];
  e.target.value = "";
  if (file) preparePhotoFile(file);
});

el("any-file-input").addEventListener("change", (e) => {
  const file = e.target.files?.[0];
  e.target.value = "";
  if (file) uploadAnyFile(file);
});

el("btn-cancel-photo").addEventListener("click", clearPendingPhoto);
function clearPendingPhoto() {
  pendingPhoto = null;
  el("photo-preview-bar").classList.add("hidden");
  el("photo-preview-img").src = "";
  updateComposerSendVisibility();
}

function preparePhotoFile(file) {
  const reader = new FileReader();
  reader.onload = () => {
    const img = new Image();
    img.onload = () => {
      const maxDim = 1024;
      let w = img.width;
      let h = img.height;
      if (w > maxDim || h > maxDim) {
        const r = Math.min(maxDim / w, maxDim / h);
        w = Math.max(1, Math.round(w * r));
        h = Math.max(1, Math.round(h * r));
      }
      const canvas = document.createElement("canvas");
      canvas.width = w;
      canvas.height = h;
      canvas.getContext("2d").drawImage(img, 0, 0, w, h);
      let quality = 0.82;
      let dataUrl = canvas.toDataURL("image/jpeg", quality);
      while (dataUrl.length > 700000 && quality > 0.35) {
        quality -= 0.12;
        dataUrl = canvas.toDataURL("image/jpeg", quality);
      }
      const base64 = dataUrl.split(",")[1] || "";
      pendingPhoto = { base64, dataUrl, mimeType: "image/jpeg" };
      el("photo-preview-img").src = dataUrl;
      el("photo-preview-bar").classList.remove("hidden");
      updateComposerSendVisibility();
    };
    img.src = reader.result;
  };
  reader.readAsDataURL(file);
}

// Drag & Drop ANY file (photo -> compressor, APK/ISO/etc -> uploadAnyFile)
const dropZone = el("chat-drop-zone");
dropZone.addEventListener("dragover", (e) => {
  e.preventDefault();
  el("drop-overlay").classList.remove("hidden");
});
dropZone.addEventListener("dragleave", (e) => {
  if (!dropZone.contains(e.relatedTarget)) el("drop-overlay").classList.add("hidden");
});
dropZone.addEventListener("drop", (e) => {
  e.preventDefault();
  el("drop-overlay").classList.add("hidden");
  const files = Array.from(e.dataTransfer?.files || []);
  if (files.length === 0) return;
  files.forEach((f) => {
    if (f.type && f.type.startsWith("image/") && files.length === 1) preparePhotoFile(f);
    else uploadAnyFile(f);
  });
});

function readFileAsBase64(file) {
  return new Promise((resolve, reject) => {
    const r = new FileReader();
    r.onload = () => {
      const res = String(r.result || "");
      const idx = res.indexOf(",");
      resolve(idx >= 0 ? res.slice(idx + 1) : res);
    };
    r.onerror = () => reject(r.error || new Error("Read failed"));
    r.readAsDataURL(file);
  });
}

async function uploadAnyFile(file) {
  if (!activePair || !currentUser || !file) return;
  if (file.size > 2 * 1024 * 1024 * 1024) {
    showToast("Maximum file size is 2 GB.");
    return;
  }
  const members = activePair.memberUids?.includes(currentUser.uid)
    ? activePair.memberUids
    : [...(activePair.memberUids || []), currentUser.uid];
  const msgRef = doc(collection(db, "pairs", activePair.id, "messages"));
  const payload = {
    senderId: currentUser.uid,
    senderDeviceId: myDeviceId,
    senderName: getDeviceName(),
    memberUids: members,
    type: "file",
    fileName: (file.name || "attachment").slice(0, 240),
    fileSize: Math.max(0, Math.round(file.size || 0)),
    mimeType: (file.type || "application/octet-stream").slice(0, 160),
    delivered: false,
    read: false,
    saved: false,
    timestamp: serverTimestamp(),
    updatedAt: serverTimestamp()
  };

  try {
    if (file.size <= INLINE_FILE_MAX_BYTES) {
      showUploadProgress(`Sending ${file.name}...`, 40);
      const b64 = await readFileAsBase64(file);
      if (b64.length <= 900000) {
        payload.fileData = b64;
        await setDoc(msgRef, payload);
        showUploadProgress(`Sent ${file.name}`, 100);
        hideUploadProgress(600);
        playChirp(920, 0.06, 0.04);
        return;
      }
    }
    const safeName = (file.name || "file").replace(/[^a-zA-Z0-9._-]/g, "_").slice(0, 120);
    const storagePath = `pairs/${activePair.id}/files/${msgRef.id}_${safeName}`;
    const sRef = ref(storage, storagePath);
    const task = uploadBytesResumable(sRef, file, { contentType: file.type || "application/octet-stream" });
    await new Promise((resolve, reject) => {
      task.on(
        "state_changed",
        (snap) => {
          const pct = snap.totalBytes ? (snap.bytesTransferred / snap.totalBytes) * 100 : 10;
          showUploadProgress(`Uploading ${file.name}...`, pct);
        },
        (err) => reject(err),
        () => resolve()
      );
    });
    const url = await getDownloadURL(sRef);
    payload.fileUrl = url.slice(0, 1024);
    payload.storagePath = storagePath.slice(0, 512);
    await setDoc(msgRef, payload);
    showUploadProgress(`Sent ${file.name}`, 100);
    hideUploadProgress(600);
    playChirp(920, 0.06, 0.04);
  } catch (err) {
    hideUploadProgress(200);
    showToast(`File upload failed (${file.name}): ${err?.message || err}`);
  }
}

el("chat-form").addEventListener("submit", async (e) => {
  e.preventDefault();
  if (!activePair || !currentUser) return;
  const text = el("chat-input").value.trim();

  if (editingMessage) {
    if (!text) return;
    const targetId = editingMessage.id;
    el("chat-input").value = "";
    clearReplyAndEdit();
    autoResizeChatInput();
    updateComposerSendVisibility();
    try {
      await updateDoc(doc(db, "pairs", activePair.id, "messages", targetId), {
        text: text.slice(0, 2000),
        edited: true,
        updatedAt: serverTimestamp()
      });
    } catch (err) {
      showToast("Edit failed: " + (err?.message || err));
    }
    return;
  }

  const members = activePair.memberUids?.includes(currentUser.uid)
    ? activePair.memberUids
    : [...(activePair.memberUids || []), currentUser.uid];
  const rTarget = replyTarget;
  clearReplyAndEdit();
  sendTypingState(false);
  delete groupDrafts[activePair.id];
  saveDrafts();

  if (pendingPhoto) {
    const p = pendingPhoto;
    clearPendingPhoto();
    el("chat-input").value = "";
    autoResizeChatInput();
    updateComposerSendVisibility();
    const payload = {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: members,
      type: "image",
      mimeType: "image/jpeg",
      imageData: p.base64,
      delivered: false,
      read: false,
      saved: false,
      timestamp: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    if (text) payload.text = text.slice(0, 2000);
    if (rTarget) payload.replyTo = rTarget;
    try {
      await addDoc(collection(db, "pairs", activePair.id, "messages"), payload);
      playChirp(880, 0.05, 0.03);
    } catch (err) {
      showToast("Photo send failed: " + (err?.message || err));
    }
    return;
  }

  if (!text) return;
  el("chat-input").value = "";
  autoResizeChatInput();
  updateComposerSendVisibility();
  const payload = {
    senderId: currentUser.uid,
    senderDeviceId: myDeviceId,
    senderName: getDeviceName(),
    memberUids: members,
    type: "text",
    text: text.slice(0, 2000),
    delivered: false,
    read: false,
    saved: false,
    timestamp: serverTimestamp(),
    updatedAt: serverTimestamp()
  };
  if (rTarget) payload.replyTo = rTarget;
  try {
    await addDoc(collection(db, "pairs", activePair.id, "messages"), payload);
    playChirp(880, 0.04, 0.03);
  } catch (err) {
    showToast("Send failed: " + (err?.message || err));
  }
});

// --- POLLS ---
function openCreatePollModal() {
  el("poll-question-input").value = "";
  el("poll-multiselect-check").checked = false;
  const box = el("poll-options-container");
  box.textContent = "";
  addPollOptionInput("Option 1");
  addPollOptionInput("Option 2");
  el("poll-modal").classList.remove("hidden");
}

function addPollOptionInput(placeholder = "Option") {
  const box = el("poll-options-container");
  if (box.children.length >= 6) return;
  const inp = document.createElement("input");
  inp.type = "text";
  inp.maxLength = 100;
  inp.placeholder = placeholder;
  inp.className = "poll-opt-input";
  box.appendChild(inp);
}

el("btn-add-poll-option").addEventListener("click", () => {
  const count = el("poll-options-container").children.length;
  addPollOptionInput(`Option ${count + 1}`);
});
el("btn-close-poll").addEventListener("click", () => el("poll-modal").classList.add("hidden"));
el("btn-submit-poll").addEventListener("click", async () => {
  if (!activePair || !currentUser) return;
  const q = el("poll-question-input").value.trim();
  const opts = Array.from(document.querySelectorAll(".poll-opt-input"))
    .map((i) => i.value.trim())
    .filter(Boolean)
    .slice(0, 6);
  if (!q || opts.length < 2) {
    showToast("Enter a question and at least 2 options.");
    return;
  }
  const members = activePair.memberUids?.includes(currentUser.uid)
    ? activePair.memberUids
    : [...(activePair.memberUids || []), currentUser.uid];
  try {
    await addDoc(collection(db, "pairs", activePair.id, "messages"), {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: members,
      type: "poll",
      pollQuestion: q.slice(0, 200),
      pollOptions: opts,
      pollMultiSelect: el("poll-multiselect-check").checked,
      delivered: false,
      read: false,
      saved: false,
      timestamp: serverTimestamp(),
      updatedAt: serverTimestamp()
    });
    el("poll-modal").classList.add("hidden");
  } catch (err) {
    showToast("Poll failed: " + (err?.message || err));
  }
});

async function voteOnPoll(msg, optionIdx) {
  if (!activePair || !currentUser) return;
  const cur = Array.isArray(msg.votes?.[currentUser.uid]) ? [...msg.votes[currentUser.uid]] : [];
  let next;
  if (msg.pollMultiSelect) {
    next = cur.includes(optionIdx) ? cur.filter((x) => x !== optionIdx) : [...cur, optionIdx];
  } else {
    next = cur.includes(optionIdx) ? [] : [optionIdx];
  }
  try {
    await updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
      [`votes.${currentUser.uid}`]: next.length ? next : deleteField(),
      updatedAt: serverTimestamp()
    });
  } catch (err) {
    showToast("Vote failed: " + (err?.message || err));
  }
}

// --- LOCATION SHARING ---
function shareCurrentLocation() {
  if (!activePair || !currentUser) return;
  if (!navigator.geolocation) {
    showToast("Location is not supported in this browser.");
    return;
  }
  navigator.geolocation.getCurrentPosition(
    async (pos) => {
      const members = activePair.memberUids?.includes(currentUser.uid)
        ? activePair.memberUids
        : [...(activePair.memberUids || []), currentUser.uid];
      try {
        await addDoc(collection(db, "pairs", activePair.id, "messages"), {
          senderId: currentUser.uid,
          senderDeviceId: myDeviceId,
          senderName: getDeviceName(),
          memberUids: members,
          type: "location",
          latitude: pos.coords.latitude,
          longitude: pos.coords.longitude,
          locationLabel: "Current Location",
          delivered: false,
          read: false,
          saved: false,
          timestamp: serverTimestamp(),
          updatedAt: serverTimestamp()
        });
      } catch (err) {
        showToast("Location send failed: " + (err?.message || err));
      }
    },
    (err) => showToast("Could not get location: " + err.message),
    { enableHighAccuracy: true, timeout: 10000 }
  );
}

// --- HOLD-TO-RECORD VOICE ---
function stopVoicePlayback() {
  try { currentAudio.pause(); } catch (_) {}
  playingMessageId = null;
}

function togglePlayVoice(msg) {
  if (playingMessageId === msg.id && !currentAudio.paused) {
    stopVoicePlayback();
    renderChatFeed();
    return;
  }
  const src = msg.audioData
    ? (msg.audioData.startsWith("data:") ? msg.audioData : `data:${msg.mimeType || "audio/webm"};base64,${msg.audioData}`)
    : (msg.audioUrl || "");
  if (!src) return;
  stopVoicePlayback();
  currentAudio.src = src;
  currentAudio.playbackRate = playbackSpeed;
  playingMessageId = msg.id;
  currentAudio.play().catch(() => {});
  renderChatFeed();
  if (!msg.read && msg.senderDeviceId !== myDeviceId && activePair) {
    updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
      delivered: true,
      read: true,
      updatedAt: serverTimestamp()
    }).catch(() => {});
  }
}
currentAudio.addEventListener("ended", () => {
  playingMessageId = null;
  renderChatFeed();
});

async function startHoldRecording() {
  if (isRecording || !activePair || !currentUser) return;
  stopVoicePlayback();
  cancelRequested = false;
  audioChunks = [];
  try {
    activeMicStream = await navigator.mediaDevices.getUserMedia({ audio: true });
    const mime = MediaRecorder.isTypeSupported("audio/webm;codecs=opus")
      ? "audio/webm;codecs=opus"
      : (MediaRecorder.isTypeSupported("audio/mp4") ? "audio/mp4" : "");
    mediaRecorder = mime ? new MediaRecorder(activeMicStream, { mimeType: mime }) : new MediaRecorder(activeMicStream);
    mediaRecorder.ondataavailable = (ev) => { if (ev.data && ev.data.size > 0) audioChunks.push(ev.data); };
    mediaRecorder.onstop = finalizeRecording;
    mediaRecorder.start();
    isRecording = true;
    recordStartMs = Date.now();
    el("btn-ptt-hold").classList.add("recording");
    el("rec-inline-bar").classList.remove("hidden");
    el("chat-input").classList.add("hidden");
    playChirp(680, 0.06, 0.04);

    if (recordTimerHandle) clearInterval(recordTimerHandle);
    recordTimerHandle = setInterval(() => {
      const elapsed = Date.now() - recordStartMs;
      el("rec-elapsed-timer").textContent = formatDuration(elapsed);
      if (elapsed >= maxDurationSec * 1000) stopHoldRecording(false);
    }, 100);
  } catch (err) {
    showToast("Microphone unavailable: " + (err?.message || err));
  }
}

function stopHoldRecording(cancel = false) {
  if (!isRecording) return;
  cancelRequested = cancel;
  isRecording = false;
  if (recordTimerHandle) { clearInterval(recordTimerHandle); recordTimerHandle = null; }
  el("btn-ptt-hold").classList.remove("recording");
  el("rec-inline-bar").classList.add("hidden");
  el("chat-input").classList.remove("hidden");
  if (mediaRecorder && mediaRecorder.state !== "inactive") {
    try { mediaRecorder.stop(); } catch (_) {}
  }
  if (activeMicStream) {
    activeMicStream.getTracks().forEach((t) => t.stop());
    activeMicStream = null;
  }
}

async function finalizeRecording() {
  const elapsed = Date.now() - recordStartMs;
  if (cancelRequested || elapsed < 350 || audioChunks.length === 0) {
    if (!cancelRequested && elapsed < 350) {
      el("hold-hint-pill").classList.remove("hidden");
      if (holdHintTimeout) clearTimeout(holdHintTimeout);
      holdHintTimeout = setTimeout(() => el("hold-hint-pill").classList.add("hidden"), 2000);
    }
    audioChunks = [];
    return;
  }
  const mimeType = mediaRecorder?.mimeType || "audio/webm";
  const blob = new Blob(audioChunks, { type: mimeType });
  audioChunks = [];
  if (!activePair || !currentUser) return;
  const members = activePair.memberUids?.includes(currentUser.uid)
    ? activePair.memberUids
    : [...(activePair.memberUids || []), currentUser.uid];
  const rTarget = replyTarget;
  clearReplyAndEdit();
  try {
    const base64 = await readFileAsBase64(blob);
    const payload = {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: members,
      type: "voice",
      durationMs: Math.min(600000, Math.max(0, Math.round(elapsed))),
      mimeType: mimeType.slice(0, 120),
      interrupt: false,
      delivered: false,
      read: false,
      saved: false,
      timestamp: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    if (rTarget) payload.replyTo = rTarget;
    if (base64.length <= 900000) {
      payload.audioData = base64;
      await addDoc(collection(db, "pairs", activePair.id, "messages"), payload);
    } else {
      const msgRef = doc(collection(db, "pairs", activePair.id, "messages"));
      const storagePath = `pairs/${activePair.id}/voice/${msgRef.id}.webm`;
      const sRef = ref(storage, storagePath);
      await uploadBytes(sRef, blob, { contentType: mimeType });
      payload.audioUrl = (await getDownloadURL(sRef)).slice(0, 1024);
      payload.storagePath = storagePath;
      await setDoc(msgRef, payload);
    }
    playChirp(980, 0.06, 0.04);
  } catch (err) {
    showToast("Voice send failed: " + (err?.message || err));
  }
}

const pttBtn = el("btn-ptt-hold");
pttBtn.addEventListener("pointerdown", (e) => {
  e.preventDefault();
  activePointerId = e.pointerId;
  try { pttBtn.setPointerCapture(e.pointerId); } catch (_) {}
  startHoldRecording();
});
pttBtn.addEventListener("pointerup", (e) => {
  if (activePointerId === e.pointerId) {
    activePointerId = null;
    stopHoldRecording(false);
  }
});
pttBtn.addEventListener("pointercancel", () => {
  activePointerId = null;
  stopHoldRecording(true);
});
el("btn-cancel-rec").addEventListener("click", () => stopHoldRecording(true));

// --- SEARCH & FILTER CHIPS + JUMP ARROWS ---
el("btn-toggle-search").addEventListener("click", () => {
  const bar = el("chat-search-bar");
  const open = bar.classList.contains("hidden");
  bar.classList.toggle("hidden", !open);
  if (open) el("chat-search-input").focus();
  else clearChatSearch();
});
el("btn-close-search").addEventListener("click", () => {
  el("chat-search-bar").classList.add("hidden");
  clearChatSearch();
});
function clearChatSearch() {
  chatSearchQuery = "";
  chatFilterMode = "all";
  searchMatchIndex = -1;
  el("chat-search-input").value = "";
  document.querySelectorAll(".filter-chip").forEach((c) => c.classList.toggle("active", c.dataset.filter === "all"));
  renderChatFeed();
}
el("chat-search-input").addEventListener("input", (e) => {
  chatSearchQuery = e.target.value;
  searchMatchIndex = -1;
  renderChatFeed();
});
document.querySelectorAll(".filter-chip").forEach((chip) => {
  chip.addEventListener("click", () => {
    chatFilterMode = chip.dataset.filter || "all";
    document.querySelectorAll(".filter-chip").forEach((c) => c.classList.toggle("active", c === chip));
    searchMatchIndex = -1;
    renderChatFeed();
  });
});
el("btn-search-prev").addEventListener("click", () => {
  if (!searchMatchIds.length) return;
  searchMatchIndex = searchMatchIndex <= 0 ? searchMatchIds.length - 1 : searchMatchIndex - 1;
  scrollToMessageId(searchMatchIds[searchMatchIndex]);
});
el("btn-search-next").addEventListener("click", () => {
  if (!searchMatchIds.length) return;
  searchMatchIndex = (searchMatchIndex + 1) % searchMatchIds.length;
  scrollToMessageId(searchMatchIds[searchMatchIndex]);
});

// --- LIGHTBOX ---
el("btn-close-lightbox").addEventListener("click", () => el("lightbox-modal").classList.add("hidden"));

// --- SETTINGS MODAL (Nickname, Pin, Mute, Desc, Disappearing, Wallpaper, Font, Export) ---
function openSettingsModal() {
  if (!activePair) return;
  const disp = getGroupDisplayTitle(activePair);
  const real = getRealGroupTitle(activePair);
  el("settings-group-title").textContent = disp;
  el("input-local-nickname").value = getLocalNickname(activePair.id);
  el("local-nickname-hint").textContent = getLocalNickname(activePair.id)
    ? `Only you see "${disp}". Others see "${real}".`
    : "Other members still see the real group name.";
  el("btn-toggle-pin-chat").textContent = pinnedChatIds.has(activePair.id) ? "📌 Unpin Chat" : "📌 Pin Chat";
  el("btn-toggle-mute-chat").textContent = mutedChatIds.has(activePair.id) ? "🔕 Unmute Alerts" : "🔔 Mute Alerts";
  el("settings-pair-code").textContent = activePair.pairCode || "----";
  el("settings-device-id").textContent = `Device: ${myDeviceId}`;
  el("input-settings-group-name").value = real;
  el("input-group-desc").value = activePair.groupDescription || "";
  el("select-disappearing").value = String(activePair.disappearingHours || 0);
  el("input-device-name").value = getDeviceName();
  el("input-about-status").value = getAboutStatus();
  el("chk-sounds").checked = soundsEnabled;
  el("chk-read-receipts").checked = readReceiptsEnabled;

  const mList = el("settings-members-list");
  mList.textContent = "";
  const entries = Object.entries(activePair.members || {});
  if (entries.length === 0) {
    const p = document.createElement("p");
    p.textContent = `${activePair.deviceA_name || "Host"}`;
    mList.appendChild(p);
  } else {
    entries.forEach(([uid, m]) => {
      const p = document.createElement("p");
      const you = uid === currentUser?.uid ? " (You)" : "";
      const on = m?.online ? " · Online" : "";
      const about = m?.about ? ` — ${m.about}` : "";
      p.textContent = `• ${m?.name || "Member"}${you}${on}${about}`;
      mList.appendChild(p);
    });
  }

  el("settings-modal").classList.remove("hidden");
}

el("btn-open-settings").addEventListener("click", openSettingsModal);
el("btn-close-settings").addEventListener("click", () => el("settings-modal").classList.add("hidden"));

el("btn-save-local-nickname").addEventListener("click", () => {
  if (!activePair) return;
  const val = el("input-local-nickname").value.trim().slice(0, 60);
  if (val) localNicknames[activePair.id] = val;
  else delete localNicknames[activePair.id];
  saveNicknames();
  renderGroupDrawerList();
  renderNotificationsUi();
  openSettingsModal();
});
el("btn-clear-local-nickname").addEventListener("click", () => {
  if (!activePair) return;
  delete localNicknames[activePair.id];
  saveNicknames();
  renderGroupDrawerList();
  renderNotificationsUi();
  openSettingsModal();
});

el("btn-toggle-pin-chat").addEventListener("click", () => {
  if (!activePair) return;
  if (pinnedChatIds.has(activePair.id)) pinnedChatIds.delete(activePair.id);
  else pinnedChatIds.add(activePair.id);
  savePinnedChats();
  renderGroupDrawerList();
  openSettingsModal();
});
el("btn-toggle-mute-chat").addEventListener("click", () => {
  if (!activePair) return;
  if (mutedChatIds.has(activePair.id)) mutedChatIds.delete(activePair.id);
  else mutedChatIds.add(activePair.id);
  saveMutedChats();
  renderGroupDrawerList();
  openSettingsModal();
});

el("btn-settings-copy").addEventListener("click", async () => {
  const code = activePair?.pairCode || "";
  if (!code) return;
  try { await navigator.clipboard.writeText(code); showToast(`Copied code ${code}.`); } catch (_) {}
});

el("btn-save-group-name").addEventListener("click", async () => {
  if (!activePair) return;
  const name = el("input-settings-group-name").value.trim().slice(0, 60);
  if (!name) return;
  try {
    await updateDoc(doc(db, "pairs", activePair.id), { groupName: name, updatedAt: serverTimestamp() });
    showToast("Shared group name updated.");
  } catch (err) {
    showToast("Rename failed: " + (err?.message || err));
  }
});

el("btn-save-group-desc").addEventListener("click", async () => {
  if (!activePair) return;
  const desc = el("input-group-desc").value.trim().slice(0, 300);
  try {
    await updateDoc(doc(db, "pairs", activePair.id), { groupDescription: desc, updatedAt: serverTimestamp() });
    showToast("Group description saved.");
  } catch (err) {
    showToast("Update failed: " + (err?.message || err));
  }
});

el("select-disappearing").addEventListener("change", async (e) => {
  if (!activePair) return;
  const hrs = Number(e.target.value) || 0;
  try {
    await updateDoc(doc(db, "pairs", activePair.id), { disappearingHours: hrs, updatedAt: serverTimestamp() });
  } catch (err) {
    showToast("Timer update failed: " + (err?.message || err));
  }
});

el("btn-save-device-name").addEventListener("click", async () => {
  const name = el("input-device-name").value.trim().slice(0, 60);
  if (!name) return;
  localStorage.setItem(LS_DEVICE_NAME, name);
  await updateOwnPresence(true);
  showToast("Display name saved.");
});

el("btn-save-about-status").addEventListener("click", async () => {
  const about = el("input-about-status").value.trim().slice(0, 80);
  localStorage.setItem(LS_ABOUT_STATUS, about || "Available");
  await updateOwnPresence(true);
  showToast("About status updated.");
});

document.querySelectorAll(".wp-swatch").forEach((b) => {
  b.addEventListener("click", () => applyWallpaper(b.dataset.wp));
});
document.querySelectorAll(".font-btn").forEach((b) => {
  b.addEventListener("click", () => applyFontSize(b.dataset.font));
});

el("chk-sounds").addEventListener("change", (e) => {
  soundsEnabled = Boolean(e.target.checked);
  localStorage.setItem(LS_SOUNDS, String(soundsEnabled));
});
el("chk-read-receipts").addEventListener("change", (e) => {
  readReceiptsEnabled = Boolean(e.target.checked);
  localStorage.setItem(LS_READ_RECEIPTS, String(readReceiptsEnabled));
});

function updateAlertsButtonLabel() {
  const btn = el("btn-enable-notifications");
  if (!btn) return;
  if (!("Notification" in window)) {
    btn.textContent = "Alerts Unavailable";
    btn.disabled = true;
  } else if (Notification.permission === "granted") {
    btn.textContent = "Alerts Enabled ✓";
  } else {
    btn.textContent = "Enable Alerts";
  }
}
updateAlertsButtonLabel();

el("btn-enable-notifications").addEventListener("click", async () => {
  if (!("Notification" in window)) { showToast("Browser notifications unsupported."); return; }
  getUnlockedAudioCtx();
  const res = await Notification.requestPermission();
  updateAlertsButtonLabel();
  if (res === "granted") {
    playMessageAlertSound();
    showToast("Message alerts enabled!");
  } else {
    showToast("Notification permission denied.");
  }
});

el("btn-export-chat").addEventListener("click", () => {
  if (!activePair) return;
  const title = getGroupDisplayTitle(activePair);
  const lines = currentMessages.map((m) => {
    const dt = m.timestamp ? new Date(tsSeconds(m.timestamp) * 1000).toLocaleString() : "";
    return `[${dt}] ${m.senderName || "Member"}: ${getMessageSummaryText(m)}`;
  });
  const blob = new Blob([`RelayLink Export — ${title}\n${"=".repeat(32)}\n\n` + lines.join("\n")], { type: "text/plain;charset=utf-8" });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = `relaylink-${title.replace(/[^a-zA-Z0-9_-]/g, "_")}.txt`;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1500);
});

el("btn-unpair").addEventListener("click", async () => {
  if (!activePair || !currentUser) return;
  const title = getGroupDisplayTitle(activePair);
  if (!confirm(`Leave ${title}?`)) return;
  const remaining = (activePair.memberUids || []).filter((uid) => uid !== currentUser.uid);
  const updates = {
    memberUids: remaining,
    [`members.${currentUser.uid}`]: deleteField(),
    [`typing.${currentUser.uid}`]: deleteField(),
    updatedAt: serverTimestamp()
  };
  if (activePair.deviceA_id === currentUser.uid) updates.deviceA_online = false;
  if (activePair.deviceB_id === currentUser.uid) updates.deviceB_online = false;
  if (remaining.length === 0) updates.status = "unpaired";
  try {
    await updateDoc(doc(db, "pairs", activePair.id), updates);
    el("settings-modal").classList.add("hidden");
  } catch (err) {
    showToast("Leave group failed: " + (err?.message || err));
  }
});

el("btn-reset-browser-config").addEventListener("click", () => {
  if (!confirm("Clear saved Firebase config from this browser?")) return;
  localStorage.removeItem(LS_FIREBASE_CONFIG);
  location.reload();
});

// --- KEYBOARD SHORTCUTS ---
document.addEventListener("keydown", (e) => {
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "k") {
    e.preventDefault();
    const isOpen = el("group-drawer").classList.contains("open");
    setDrawerOpen(!isOpen);
    if (!isOpen) setTimeout(() => el("drawer-search-input").focus(), 100);
  } else if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "f" && !el("view-workspace").classList.contains("hidden")) {
    e.preventDefault();
    el("chat-search-bar").classList.remove("hidden");
    el("chat-search-input").focus();
  } else if (e.key === "Escape") {
    setDrawerOpen(false);
    ["settings-modal", "new-group-modal", "notifications-modal", "forward-modal", "lightbox-modal", "poll-modal", "msg-info-modal"].forEach((id) => {
      el(id).classList.add("hidden");
    });
    el("attach-menu-popup").classList.add("hidden");
    el("emoji-picker-popup").classList.add("hidden");
    el("reaction-picker").classList.add("hidden");
  }
});

// --- LIVE OFFLINE / ONLINE STATUS INDICATOR ---
function syncConnectivityBanner() {
  const banner = el("offline-status-banner");
  if (!banner) return;
  banner.classList.toggle("hidden", navigator.onLine !== false);
}
window.addEventListener("online", syncConnectivityBanner);
window.addEventListener("offline", syncConnectivityBanner);
syncConnectivityBanner();

// --- BOOTSTRAP ---
(async function init() {
  const cfg = await loadFirebaseConfig();
  if (!cfg) {
    switchView("config");
    return;
  }
  await bootFirebase(cfg);
})();
