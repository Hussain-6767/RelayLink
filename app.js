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
const RTC_CONFIG = {
  iceServers: [
    { urls: "stun:stun.l.google.com:19302" },
    { urls: "stun:stun1.l.google.com:19302" }
  ]
};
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
let unsubCalls = null;
const bgGroupUnsubs = new Map();
const bgCallUnsubs = new Map();
const bgGroupInitialized = new Set();
const groupLastMessages = new Map();
const groupAllMessagesCache = new Map(); // groupId -> latest messages array for Calls/Files/Starred tabs
const seenNotificationMsgIds = new Set();
let activityNotifications = [];
let ringVibrateTimer = null;
let titleFlashTimer = null;
let baseDocTitle = document.title || "RelayLink";
let unreadTabCount = 0;
let activeCallBrowserNotif = null;
let sharedMsgAudioCtx = null;
let heartbeatTimer = null;
let fcmToken = null;

// Chat UI State
let currentMessages = [];
let chatSearchQuery = "";
let chatFilterMode = "all";
let searchMatchIds = [];
let searchMatchIndex = -1;
let drawerTab = "chats"; // chats | calls | files | starred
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

// Voice & Video Call State
let activeCall = null; // { id, pairId, data }
let callMinimized = false;
let callMuted = false;
let callSpeaker = false;
let callHeld = false;
let callVideoEnabled = true;
let callFacingMode = "user";
let callHasRemoteVideo = false;
let callPeerConnection = null;
let callLocalStream = null;
let callRemoteStream = null;
let callTimerInterval = null;
let callStartedLocalMs = 0;
let unsubCandidates = null;
let addedCandidateIds = new Set();
let ringToneTimer = null;
let activeCallAudioCtx = null;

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
    if (activeCallAudioCtx && activeCallAudioCtx.state === "suspended") {
      activeCallAudioCtx.resume().catch(() => {});
    }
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

function startTitleFlash(label) {
  stopTitleFlash();
  let flip = false;
  document.title = label;
  titleFlashTimer = setInterval(() => {
    flip = !flip;
    document.title = flip ? baseDocTitle : label;
  }, 900);
}

function stopTitleFlash() {
  if (titleFlashTimer) {
    clearInterval(titleFlashTimer);
    titleFlashTimer = null;
  }
  updateHiddenTabTitle();
}

function updateHiddenTabTitle() {
  if (document.hidden && unreadTabCount > 0) {
    document.title = `(${unreadTabCount}) ${baseDocTitle}`;
  } else {
    document.title = baseDocTitle;
  }
}

function closeCallBrowserNotification() {
  if (activeCallBrowserNotif) {
    try { activeCallBrowserNotif.close(); } catch (_) {}
    activeCallBrowserNotif = null;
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

function showBrowserCallNotification(groupId, groupTitle, callerName, isVideo = false) {
  if (!("Notification" in window) || Notification.permission !== "granted") return;
  closeCallBrowserNotification();
  try {
    const n = new Notification(`Incoming ${isVideo ? "Video " : ""}Call · ${callerName}`, {
      body: `${groupTitle} — Tap to answer`,
      icon: "./app-icon-192.png",
      tag: "relaylink-incoming-call",
      renotify: true,
      requireInteraction: true,
      vibrate: [800, 350, 800, 350]
    });
    n.onclick = () => {
      try { window.focus(); } catch (_) {}
      n.close();
      if (groupId) selectGroup(groupId);
    };
    activeCallBrowserNotif = n;
  } catch (_) {}
}

function startRingtone(incoming) {
  stopRingtone();
  if (incoming) {
    // Pulse device vibration continuously on incoming calls (works on mobile web!)
    vibratePattern([800, 350, 800, 350]);
    ringVibrateTimer = setInterval(() => vibratePattern([800, 350, 800, 350]), 2300);
  }
  if (!soundsEnabled && !incoming) return;

  let toggle = false;
  const playPulse = () => {
    try {
      if (!activeCallAudioCtx) {
        activeCallAudioCtx = getUnlockedAudioCtx() || new (window.AudioContext || window.webkitAudioContext)();
      }
      const ctx = activeCallAudioCtx;
      if (ctx.state === "suspended") ctx.resume().catch(() => {});
      const now = ctx.currentTime;
      const osc1 = ctx.createOscillator();
      const osc2 = ctx.createOscillator();
      const gain = ctx.createGain();
      const comp = ctx.createDynamicsCompressor();
      if (incoming) {
        // Loud unmistakable dual-tone classic trill (uses dynamics compressor so it stays loud & clean)
        toggle = !toggle;
        osc1.type = "triangle";
        osc2.type = "sine";
        osc1.frequency.setValueAtTime(toggle ? 659.25 : 587.33, now);
        osc2.frequency.setValueAtTime(toggle ? 880 : 783.99, now);
        gain.gain.setValueAtTime(0.001, now);
        gain.gain.linearRampToValueAtTime(0.62, now + 0.03);
        gain.gain.setValueAtTime(0.58, now + 0.42);
        gain.gain.exponentialRampToValueAtTime(0.001, now + 0.72);
        osc1.connect(gain);
        osc2.connect(gain);
        gain.connect(comp);
        comp.connect(ctx.destination);
        osc1.start(now);
        osc2.start(now);
        osc1.stop(now + 0.75);
        osc2.stop(now + 0.75);
      } else {
        osc1.type = "sine";
        osc2.type = "sine";
        osc1.frequency.value = 440;
        osc2.frequency.value = 480;
        gain.gain.setValueAtTime(0.14, now);
        gain.gain.exponentialRampToValueAtTime(0.001, now + 0.9);
        osc1.connect(gain);
        osc2.connect(gain);
        gain.connect(ctx.destination);
        osc1.start(now);
        osc2.start(now);
        osc1.stop(now + 0.9);
        osc2.stop(now + 0.9);
      }
    } catch (_) {}
  };
  playPulse();
  ringToneTimer = setInterval(playPulse, incoming ? 950 : 2800);
}

function stopRingtone() {
  if (ringToneTimer) {
    clearInterval(ringToneTimer);
    ringToneTimer = null;
  }
  if (ringVibrateTimer) {
    clearInterval(ringVibrateTimer);
    ringVibrateTimer = null;
  }
  vibratePattern(0);
  stopTitleFlash();
  closeCallBrowserNotification();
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

// --- SAFE LINK RENDERER (NO innerHTML) ---
function appendLinkedText(container, text) {
  const str = String(text || "");
  const urlRegex = /(https?:\/\/[^\s<>"']+)/gi;
  let lastIndex = 0;
  let match;
  while ((match = urlRegex.exec(str)) !== null) {
    if (match.index > lastIndex) {
      container.appendChild(document.createTextNode(str.slice(lastIndex, match.index)));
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
        container.appendChild(document.createTextNode(rawUrl));
      }
    } catch (_) {
      container.appendChild(document.createTextNode(rawUrl));
    }
    lastIndex = urlRegex.lastIndex;
  }
  if (lastIndex < str.length) {
    container.appendChild(document.createTextNode(str.slice(lastIndex)));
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
    case "call": {
      const kind = msg.callType === "video" ? "video" : "voice";
      const label = msg.callStatus === "missed"
        ? `Missed ${kind} call`
        : msg.callStatus === "declined"
          ? `Declined ${kind} call`
          : `${kind === "video" ? "Video" : "Voice"} call (${formatDuration((msg.callDurationSec || 0) * 1000)})`;
      return `${kind === "video" ? "📹" : "📞"} ${label}`;
    }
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

// --- FIREBASE CONFIG ---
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
  try {
    const saved = localStorage.getItem(LS_FIREBASE_CONFIG);
    if (saved) {
      const parsed = JSON.parse(saved);
      if (isValidFirebaseConfig(parsed)) return parsed;
    }
  } catch (_) {}
  try {
    const mod = await import("./firebase-config.js");
    if (isValidFirebaseConfig(mod?.firebaseConfig)) return mod.firebaseConfig;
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
  if (activeCall) await endCurrentCall();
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
  if (unsubCalls) { unsubCalls(); unsubCalls = null; }
  bgGroupUnsubs.forEach((u) => u());
  bgGroupUnsubs.clear();
  bgCallUnsubs.forEach((u) => u());
  bgCallUnsubs.clear();
  bgGroupInitialized.clear();
  groupLastMessages.clear();
  groupAllMessagesCache.clear();
  stopRingtone();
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
      if (unsubCalls) { unsubCalls(); unsubCalls = null; }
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
      subscribeActiveCalls(picked.id);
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
  subscribeActiveCalls(groupId);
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
                if (!titleFlashTimer) updateHiddenTabTitle();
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
  syncBgCallListeners(groups);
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

// --- DRAWER (CHATS / CALLS / FILES / STARRED) ---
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
    const typeFilter = drawerTab === "calls" ? "call" : drawerTab === "files" ? "file" : "starred";
    const items = [];
    userGroups.forEach((grp) => {
      const msgs = groupAllMessagesCache.get(grp.id) || [];
      msgs.forEach((m) => {
        if (typeFilter === "starred" && m.saved) items.push({ grp, msg: m });
        else if (typeFilter === "file" && m.type === "file") items.push({ grp, msg: m });
        else if (typeFilter === "call" && m.type === "call") items.push({ grp, msg: m });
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
    if (!titleFlashTimer) document.title = baseDocTitle;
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
  unsubMessages = onSnapshot(collection(db, "pairs", pairId, "messages"), (snap) => {
    const msgs = [];
    snap.forEach((d) => msgs.push({ id: d.id, ...d.data() }));
    msgs.sort((a, b) => tsSeconds(a.timestamp) - tsSeconds(b.timestamp));
    currentMessages = msgs;
    renderChatFeed();
    if (readReceiptsEnabled) markIncomingMessagesRead(pairId, msgs);
  }, (err) => {
    showToast("Message sync error: " + (err?.message || err));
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
    if (cutoffSec > 0 && m.timestamp && tsSeconds(m.timestamp) < cutoffSec) return false;
    if (chatFilterMode === "starred" && !m.saved) return false;
    if (chatFilterMode === "image" && m.type !== "image") return false;
    if (chatFilterMode === "file" && m.type !== "file") return false;
    if (chatFilterMode === "voice" && m.type !== "voice") return false;
    if (chatFilterMode === "poll" && m.type !== "poll") return false;
    if (chatFilterMode === "call" && m.type !== "call") return false;
    if (q) {
      const hay = `${m.senderName || ""} ${m.text || ""} ${m.fileName || ""} ${m.pollQuestion || ""} ${m.locationLabel || ""}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });
}

function renderChatFeed() {
  const listEl = el("chat-list");
  const nearBottom = listEl.scrollHeight - listEl.scrollTop - listEl.clientHeight < 140;
  const prevScroll = listEl.scrollTop;

  const visible = getVisibleMessages();
  searchMatchIds = visible.map((m) => m.id);
  if (chatSearchQuery || chatFilterMode !== "all") {
    el("chat-search-count").textContent = `${visible.length}`;
  } else {
    el("chat-search-count").textContent = "";
  }

  listEl.textContent = "";

  if (visible.length === 0) {
    const empty = document.createElement("div");
    empty.className = "date-pill";
    empty.style.marginTop = "2rem";
    empty.textContent = currentMessages.length > 0
      ? "No matching messages."
      : "No messages yet. Say hello, drop any file (APK, ISO, ZIP...), start a poll, or call!";
    listEl.appendChild(empty);
    return;
  }

  let lastDate = "";
  let lastSenderKey = "";

  visible.forEach((msg) => {
    const dLabel = formatDateLabel(msg.timestamp);
    if (dLabel !== lastDate) {
      lastDate = dLabel;
      lastSenderKey = "";
      const pill = document.createElement("div");
      pill.className = "date-pill";
      pill.textContent = dLabel;
      listEl.appendChild(pill);
    }

    const senderKey = `${msg.senderId}_${msg.senderDeviceId}`;
    const isFirst = senderKey !== lastSenderKey;
    lastSenderKey = senderKey;

    listEl.appendChild(buildMessageRow(msg, isFirst));
  });

  if (nearBottom || prevScroll === 0) {
    listEl.scrollTop = listEl.scrollHeight;
  }
}

function buildMessageRow(msg, isFirst) {
  const isMine = msg.senderDeviceId === myDeviceId;
  const row = document.createElement("div");
  row.className = "bubble-row" + (isMine ? " mine" : "") + (!isFirst ? " grouped" : "");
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
  } else if (msg.type === "call") {
    bubble.appendChild(buildCallLogCard(msg));
  } else {
    const txt = document.createElement("div");
    txt.className = "bubble-text";
    appendLinkedText(txt, msg.text || "");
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
    appendLinkedText(cap, msg.text);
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

function buildCallLogCard(msg) {
  const wrap = document.createElement("div");
  wrap.className = "call-log-card";
  const ic = document.createElement("span");
  const missed = msg.callStatus === "missed" || msg.callStatus === "declined";
  const isVideo = msg.callType === "video";
  ic.className = "call-log-icon" + (missed ? " missed" : "");
  ic.textContent = missed ? "📵" : (isVideo ? "📹" : "📞");
  const txt = document.createElement("span");
  txt.textContent = msg.callStatus === "missed"
    ? `Missed ${isVideo ? "video" : "voice"} call`
    : msg.callStatus === "declined"
      ? `Declined ${isVideo ? "video" : "voice"} call`
      : `${isVideo ? "Video" : "Voice"} call · ${formatDuration((msg.callDurationSec || 0) * 1000)}`;
  wrap.append(ic, txt);
  return wrap;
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
  const list = el("chat-list");
  const dist = list.scrollHeight - list.scrollTop - list.clientHeight;
  el("btn-scroll-bottom").classList.toggle("hidden", dist < 180);
});
el("btn-scroll-bottom").addEventListener("click", () => {
  const list = el("chat-list");
  list.scrollTop = list.scrollHeight;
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
function updateComposerSendVisibility() {
  const hasContent = el("chat-input").value.trim().length > 0 || Boolean(pendingPhoto);
  el("btn-send-text").classList.toggle("hidden", !hasContent);
}

el("chat-input").addEventListener("input", (e) => {
  updateComposerSendVisibility();
  handleComposerTyping(e.target.value);
  saveDraftForCurrentGroup();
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

// --- VOICE CALLING (WebRTC + Firestore Signaling across ALL groups) ---
function subscribeActiveCalls(_pairId) {
  // All joined groups are continuously monitored by syncBgCallListeners(userGroups).
}

function syncBgCallListeners(groups) {
  const valid = new Set(groups.map((g) => g.id));
  for (const [gid, unsub] of bgCallUnsubs.entries()) {
    if (!valid.has(gid)) {
      unsub();
      bgCallUnsubs.delete(gid);
      if (activeCall && activeCall.pairId === gid) {
        teardownCallLocal(false);
      }
    }
  }
  groups.slice(0, 15).forEach((grp) => {
    if (bgCallUnsubs.has(grp.id)) return;
    const unsub = onSnapshot(collection(db, "pairs", grp.id, "calls"), (snap) => {
      let newest = null;
      snap.forEach((d) => {
        const data = d.data();
        if (data.status === "ringing" || data.status === "active") {
          if (!newest || tsSeconds(data.createdAt) >= tsSeconds(newest.data.createdAt)) {
            newest = { id: d.id, pairId: grp.id, data };
          }
        } else if (activeCall && activeCall.id === d.id && (data.status === "ended" || data.status === "declined")) {
          teardownCallLocal(false);
        }
      });

      if (newest) {
        const isMine = newest.data.callerId === currentUser?.uid;
        if (activeCall && activeCall.pairId !== grp.id && newest.data.status !== "ringing") {
          return;
        }
        if (!activeCall || activeCall.id !== newest.id) {
          activeCall = newest;
          callMinimized = false;
          callMuted = false;
          callHeld = false;
          if (!isMine && newest.data.status === "ringing") {
            if (activePair?.id !== grp.id) {
              selectGroup(grp.id);
            }
            const gTitle = getGroupDisplayTitle(grp);
            const caller = newest.data.callerName || "Member";
            const isVideo = newest.data.callType === "video";
            startRingtone(true);
            startTitleFlash(`${isVideo ? "📹" : "📞"} ${caller} is ${isVideo ? "video " : ""}calling...`);
            showBrowserCallNotification(grp.id, gTitle, caller, isVideo);
          }
          renderCallUi();
        } else {
          activeCall = newest;
          renderCallUi();
          if (newest.data.status === "active") {
            stopRingtone();
            if (!callTimerInterval) startCallTimer(newest.data.startedAtMs || Date.now());
            if (isMine && newest.data.answer && callPeerConnection && !callPeerConnection.currentRemoteDescription) {
              try {
                const desc = JSON.parse(newest.data.answer);
                callPeerConnection.setRemoteDescription(new RTCSessionDescription(desc)).catch(() => {});
              } catch (_) {}
            }
          }
        }
      } else if (activeCall && activeCall.pairId === grp.id) {
        teardownCallLocal(false);
      }
    }, () => {});
    bgCallUnsubs.set(grp.id, unsub);
  });
}

function renderCallUi() {
  const overlay = el("call-overlay");
  const minBar = el("minimized-call-bar");
  if (!activeCall) {
    overlay.classList.add("hidden");
    overlay.classList.remove("is-video");
    minBar.classList.add("hidden");
    return;
  }
  const grp = userGroups.find((g) => g.id === activeCall.pairId) || activePair;
  const title = getGroupDisplayTitle(grp);
  const isMine = activeCall.data.callerId === currentUser?.uid;
  const status = activeCall.data.status;
  const isVideo = activeCall.data.callType === "video";
  const isIncomingRinging = status === "ringing" && !isMine;
  const hasLocalVideoTrack = Boolean(callLocalStream && callLocalStream.getVideoTracks().length > 0 && callVideoEnabled);

  overlay.classList.toggle("is-video", isVideo);
  el("call-type-pill").textContent = isVideo ? "🔒 RelayLink Video Call" : "🔒 RelayLink Voice Call";
  el("call-accept-icon").textContent = isVideo ? "📹" : "📞";

  const remoteVid = el("call-remote-video");
  const localVid = el("call-local-video");
  const scrim = el("call-video-scrim");
  const center = el("call-center");
  const showRemoteVid = isVideo && callHasRemoteVideo;
  const showLocalVid = isVideo && hasLocalVideoTrack;
  remoteVid.classList.toggle("hidden", !showRemoteVid);
  localVid.classList.toggle("hidden", !showLocalVid);
  localVid.classList.toggle("mirrored", callFacingMode === "user");
  scrim.classList.toggle("hidden", !(showRemoteVid || showLocalVid));
  center.classList.toggle("compact-video", showRemoteVid);

  el("call-title").textContent = title;
  el("call-avatar-initials").textContent = getInitials(title);
  el("min-call-label").textContent = `${isVideo ? "📹 " : ""}${title}`;

  if (status === "ringing") {
    el("call-status-text").textContent = isMine
      ? (isVideo ? "Video calling..." : "Calling...")
      : `${activeCall.data.callerName || "Member"} is ${isVideo ? "video " : ""}calling...`;
    el("call-timer").classList.add("hidden");
  } else if (callHeld) {
    el("call-status-text").textContent = "On hold";
    el("call-timer").classList.remove("hidden");
  } else {
    el("call-status-text").textContent = isVideo && !callHasRemoteVideo ? "Camera on · Connected" : "Connected";
    el("call-timer").classList.remove("hidden");
  }

  el("call-incoming-actions").classList.toggle("hidden", !isIncomingRinging);
  el("call-active-actions").classList.toggle("hidden", isIncomingRinging);
  el("btn-call-camera").classList.toggle("hidden", !isVideo);
  el("btn-call-flip-cam").classList.toggle("hidden", !isVideo);
  el("btn-call-camera").classList.toggle("active", !callVideoEnabled);
  el("btn-call-mute").classList.toggle("active", callMuted);
  el("btn-call-speaker").classList.toggle("active", callSpeaker);
  el("btn-call-hold").classList.toggle("active", callHeld);

  const pRow = el("call-participants-row");
  pRow.textContent = "";
  Object.values(activeCall.data.participants || {}).forEach((p) => {
    const chip = document.createElement("span");
    chip.className = "call-participant-chip";
    chip.textContent = p?.name || "Member";
    pRow.appendChild(chip);
  });

  overlay.classList.toggle("hidden", callMinimized);
  minBar.classList.toggle("hidden", !callMinimized);
}

function startCallTimer(startMs) {
  callStartedLocalMs = startMs || Date.now();
  if (callTimerInterval) clearInterval(callTimerInterval);
  const tick = () => {
    const str = formatDuration(Date.now() - callStartedLocalMs);
    el("call-timer").textContent = str;
    el("min-call-timer").textContent = str;
  };
  tick();
  callTimerInterval = setInterval(tick, 1000);
}

async function setupRtcPeer(pairId, callId, isCaller, wantVideo = false) {
  try {
    callVideoEnabled = wantVideo;
    callHasRemoteVideo = false;
    try {
      callLocalStream = await navigator.mediaDevices.getUserMedia(
        wantVideo
          ? { audio: true, video: { facingMode: callFacingMode, width: { ideal: 1280 }, height: { ideal: 720 } } }
          : { audio: true }
      );
    } catch (mediaErr) {
      if (wantVideo) {
        showToast("Camera unavailable — joining with audio only.");
        callVideoEnabled = false;
        callLocalStream = await navigator.mediaDevices.getUserMedia({ audio: true });
      } else {
        throw mediaErr;
      }
    }

    const localVid = el("call-local-video");
    if (localVid) localVid.srcObject = wantVideo && callLocalStream.getVideoTracks().length > 0 ? callLocalStream : null;

    callPeerConnection = new RTCPeerConnection(RTC_CONFIG);
    callRemoteStream = new MediaStream();
    const remoteAudio = el("call-remote-audio");
    const remoteVid = el("call-remote-video");
    remoteAudio.srcObject = callRemoteStream;
    if (remoteVid) remoteVid.srcObject = callRemoteStream;

    callLocalStream.getTracks().forEach((track) => callPeerConnection.addTrack(track, callLocalStream));
    callPeerConnection.ontrack = (ev) => {
      const stream = ev.streams && ev.streams[0];
      if (stream) {
        stream.getTracks().forEach((t) => {
          if (!callRemoteStream.getTracks().some((existing) => existing.id === t.id)) {
            callRemoteStream.addTrack(t);
          }
          if (t.kind === "video") {
            callHasRemoteVideo = true;
            renderCallUi();
          }
        });
      } else if (ev.track) {
        callRemoteStream.addTrack(ev.track);
        if (ev.track.kind === "video") {
          callHasRemoteVideo = true;
          renderCallUi();
        }
      }
    };

    const candCol = collection(db, "pairs", pairId, "calls", callId, "candidates");
    callPeerConnection.onicecandidate = (ev) => {
      if (ev.candidate) {
        addDoc(candCol, {
          senderId: currentUser.uid,
          role: isCaller ? "caller" : "callee",
          candidate: JSON.stringify(ev.candidate.toJSON())
        }).catch(() => {});
      }
    };

    addedCandidateIds = new Set();
    if (unsubCandidates) unsubCandidates();
    unsubCandidates = onSnapshot(candCol, (snap) => {
      snap.forEach((d) => {
        if (addedCandidateIds.has(d.id)) return;
        const c = d.data();
        if (c.senderId === currentUser?.uid) return;
        addedCandidateIds.add(d.id);
        try {
          const obj = JSON.parse(c.candidate);
          callPeerConnection?.addIceCandidate(new RTCIceCandidate(obj)).catch(() => {});
        } catch (_) {}
      });
    }, () => {});
  } catch (err) {
    showToast(wantVideo ? "Camera & microphone permission needed for video call." : "Microphone permission needed for voice call.");
  }
}

async function startCallWithType(callType) {
  if (!activePair || !currentUser || activeCall) return;
  const isVideo = callType === "video";
  const callRef = doc(collection(db, "pairs", activePair.id, "calls"));
  try {
    await setupRtcPeer(activePair.id, callRef.id, true, isVideo);
    let offerStr = null;
    if (callPeerConnection) {
      const offer = await callPeerConnection.createOffer();
      await callPeerConnection.setLocalDescription(offer);
      offerStr = JSON.stringify(offer);
    }
    const callData = {
      callerId: currentUser.uid,
      callerDeviceId: myDeviceId,
      callerName: getDeviceName(),
      callType: isVideo ? "video" : "voice",
      status: "ringing",
      participants: {
        [currentUser.uid]: { name: getDeviceName(), joinedAtMs: Date.now() }
      },
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    if (offerStr) callData.offer = offerStr.slice(0, 29000);
    await setDoc(callRef, callData);
    activeCall = { id: callRef.id, pairId: activePair.id, data: callData };
    callMinimized = false;
    startRingtone(false);
    renderCallUi();
  } catch (err) {
    teardownCallLocal(false);
    showToast("Could not start call: " + (err?.message || err));
  }
}

el("btn-start-voice-call").addEventListener("click", () => startCallWithType("voice"));
el("btn-start-video-call")?.addEventListener("click", () => startCallWithType("video"));

el("btn-call-accept").addEventListener("click", async () => {
  if (!activeCall || !currentUser) return;
  stopRingtone();
  const { pairId, id, data } = activeCall;
  const isVideo = data.callType === "video";
  try {
    await setupRtcPeer(pairId, id, false, isVideo);
    const updates = {
      status: "active",
      startedAtMs: data.startedAtMs || Date.now(),
      [`participants.${currentUser.uid}`]: { name: getDeviceName(), joinedAtMs: Date.now() },
      updatedAt: serverTimestamp()
    };
    if (data.offer && callPeerConnection) {
      const offer = JSON.parse(data.offer);
      await callPeerConnection.setRemoteDescription(new RTCSessionDescription(offer));
      const answer = await callPeerConnection.createAnswer();
      await callPeerConnection.setLocalDescription(answer);
      updates.answer = JSON.stringify(answer).slice(0, 29000);
    }
    await updateDoc(doc(db, "pairs", pairId, "calls", id), updates);
    startCallTimer(updates.startedAtMs);
    renderCallUi();
  } catch (err) {
    showToast("Answer failed: " + (err?.message || err));
  }
});

el("btn-call-decline").addEventListener("click", async () => {
  if (!activeCall) return;
  const { pairId, id, data } = activeCall;
  stopRingtone();
  try {
    await updateDoc(doc(db, "pairs", pairId, "calls", id), {
      status: "declined",
      endedAtMs: Date.now(),
      updatedAt: serverTimestamp()
    });
    await writeCallLogMessage(pairId, "declined", 0, data?.callType || "voice");
  } catch (_) {}
  teardownCallLocal(false);
});

async function endCurrentCall() {
  if (!activeCall) return;
  const { pairId, id, data } = activeCall;
  const wasActive = data.status === "active";
  const durSec = wasActive && callStartedLocalMs ? Math.max(0, Math.round((Date.now() - callStartedLocalMs) / 1000)) : 0;
  try {
    await updateDoc(doc(db, "pairs", pairId, "calls", id), {
      status: "ended",
      endedAtMs: Date.now(),
      updatedAt: serverTimestamp()
    });
    await writeCallLogMessage(pairId, wasActive ? "ended" : "missed", durSec, data?.callType || "voice");
  } catch (_) {}
  teardownCallLocal(false);
}

async function writeCallLogMessage(pairId, callStatus, durSec, callType = "voice") {
  if (!currentUser) return;
  const grp = userGroups.find((g) => g.id === pairId) || activePair;
  const members = grp?.memberUids?.includes(currentUser.uid) ? grp.memberUids : [currentUser.uid];
  await addDoc(collection(db, "pairs", pairId, "messages"), {
    senderId: currentUser.uid,
    senderDeviceId: myDeviceId,
    senderName: getDeviceName(),
    memberUids: members,
    type: "call",
    callStatus,
    callDurationSec: durSec,
    callType: callType === "video" ? "video" : "voice",
    delivered: false,
    read: false,
    saved: false,
    timestamp: serverTimestamp(),
    updatedAt: serverTimestamp()
  }).catch(() => {});
}

function teardownCallLocal() {
  stopRingtone();
  if (callTimerInterval) { clearInterval(callTimerInterval); callTimerInterval = null; }
  callStartedLocalMs = 0;
  if (unsubCandidates) { unsubCandidates(); unsubCandidates = null; }
  if (callPeerConnection) { try { callPeerConnection.close(); } catch (_) {} callPeerConnection = null; }
  if (callLocalStream) { callLocalStream.getTracks().forEach((t) => t.stop()); callLocalStream = null; }
  el("call-remote-audio").srcObject = null;
  const remoteVid = el("call-remote-video");
  const localVid = el("call-local-video");
  if (remoteVid) remoteVid.srcObject = null;
  if (localVid) localVid.srcObject = null;
  activeCall = null;
  callMinimized = false;
  callMuted = false;
  callHeld = false;
  callVideoEnabled = true;
  callHasRemoteVideo = false;
  renderCallUi();
}

el("btn-call-end").addEventListener("click", endCurrentCall);
el("btn-min-call-end").addEventListener("click", endCurrentCall);
el("btn-call-minimize").addEventListener("click", () => { callMinimized = true; renderCallUi(); });
el("btn-min-call-expand").addEventListener("click", () => { callMinimized = false; renderCallUi(); });

el("btn-call-camera")?.addEventListener("click", () => {
  callVideoEnabled = !callVideoEnabled;
  if (callLocalStream) {
    callLocalStream.getVideoTracks().forEach((t) => { t.enabled = callVideoEnabled; });
  }
  renderCallUi();
});

el("btn-call-flip-cam")?.addEventListener("click", async () => {
  if (!activeCall || activeCall.data.callType !== "video" || !callLocalStream) return;
  callFacingMode = callFacingMode === "user" ? "environment" : "user";
  try {
    const newCam = await navigator.mediaDevices.getUserMedia({
      video: { facingMode: callFacingMode, width: { ideal: 1280 }, height: { ideal: 720 } }
    });
    const newTrack = newCam.getVideoTracks()[0];
    if (!newTrack) return;
    newTrack.enabled = callVideoEnabled;
    const oldTrack = callLocalStream.getVideoTracks()[0];
    if (oldTrack) {
      callLocalStream.removeTrack(oldTrack);
      oldTrack.stop();
    }
    callLocalStream.addTrack(newTrack);
    const sender = callPeerConnection?.getSenders().find((s) => s.track && s.track.kind === "video");
    if (sender) await sender.replaceTrack(newTrack);
    const localVid = el("call-local-video");
    if (localVid) localVid.srcObject = callLocalStream;
    renderCallUi();
  } catch (_) {
    callFacingMode = callFacingMode === "user" ? "environment" : "user";
    showToast("Could not switch camera.");
  }
});

el("btn-call-mute").addEventListener("click", () => {
  callMuted = !callMuted;
  if (callLocalStream) callLocalStream.getAudioTracks().forEach((t) => { t.enabled = !callMuted && !callHeld; });
  renderCallUi();
});
el("btn-call-hold").addEventListener("click", () => {
  callHeld = !callHeld;
  if (callLocalStream) callLocalStream.getAudioTracks().forEach((t) => { t.enabled = !callMuted && !callHeld; });
  el("call-remote-audio").muted = callHeld;
  renderCallUi();
});
el("btn-call-speaker").addEventListener("click", () => {
  callSpeaker = !callSpeaker;
  const audio = el("call-remote-audio");
  audio.volume = callSpeaker ? 1.0 : 0.72;
  renderCallUi();
});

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
    showToast("Message & call alerts enabled!");
  } else {
    showToast("Notification permission denied.");
  }
});

let testRingTimeout = null;
el("btn-test-ring")?.addEventListener("click", () => {
  getUnlockedAudioCtx();
  startRingtone(true);
  showToast("Playing loud test ring & vibration...");
  if (testRingTimeout) clearTimeout(testRingTimeout);
  testRingTimeout = setTimeout(() => {
    if (!activeCall) stopRingtone();
  }, 2600);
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
  }
});

// --- BOOTSTRAP ---
(async function init() {
  const cfg = await loadFirebaseConfig();
  if (!cfg) {
    switchView("config");
    return;
  }
  await bootFirebase(cfg);
})();
