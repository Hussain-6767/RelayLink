<div align="center">

# RelayLink

**Instant two-way walkie-talkie, text relay, and voicemail sync between PC & Android.**

![Web + Android](https://img.shields.io/badge/Platform-Web%20%2B%20Android-f59e0b?style=flat-square)
![Firebase](https://img.shields.io/badge/Sync-Firebase%20Firestore-10b981?style=flat-square)
![GitHub Actions](https://img.shields.io/badge/Deploy-GitHub%20Pages-1c2633?style=flat-square)

</div>

---

## Features

- **Push-to-Talk & Spacebar PTT** — Hold to talk on mobile or desktop, or use **Tap Rec** for hands-free recording.
- **30s / 60s Reverse Timer** — Visual countdown that automatically transmits when it reaches `00:00`.
- **Direct Interrupt Playback** — Incoming voice notes play right away when **Direct Interrupt** is active, and starting a recording interrupts playback immediately.
- **Voicemail Inbox** — Listen, scrub, bookmark **Saved** clips, or delete recordings from both devices.
- **Live Text Chat & Presence** — Real-time delivery status (`QUEUED`, `DELIVERED`, `READ`), online indicators, and automatic offline sync.

---

## Quick Start

1. Sign in with **Google** on both the Web Console and the Android app.
2. Click **Create Pairing Code** on one device and enter the 6-character code on the other.
3. Select **30s** or **60s**, toggle **Direct Interrupt**, and hold **Hold to Talk** (or **Spacebar** on PC).

---

## Hosting Setup

- **Secrets:** Keep Firebase keys out of the repo using GitHub **Settings → Secrets and variables → Actions** (`FIREBASE_API_KEY`, `FIREBASE_AUTH_DOMAIN`, `FIREBASE_PROJECT_ID`, `FIREBASE_STORAGE_BUCKET`, `FIREBASE_MESSAGING_SENDER_ID`, `FIREBASE_DATABASE_ID`).
- **Pages:** Enable **Settings → Pages → Source: GitHub Actions** and authorize your `github.io` domain under **Firebase Authentication → Authorized domains**.
