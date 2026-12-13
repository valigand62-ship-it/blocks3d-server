'use strict';
/* Сервер «Блоки 3D»: аккаунты (ник+пароль), друзья по нику, приглашения, комнаты игры.
   Запуск: npm install && npm start   (нужен Node.js 18+) */
const http = require('http'), crypto = require('crypto'), fs = require('fs'), { promisify } = require('util');
const { WebSocketServer } = require('ws');
const scrypt = promisify(crypto.scrypt);

const PORT = +process.env.PORT || 8080;
const FILE = process.env.DATA_FILE || 'data.json';
const UP = process.env.UPSTASH_REDIS_REST_URL, UT = process.env.UPSTASH_REDIS_REST_TOKEN; // необязательно: постоянное хранилище
const NICK = /^[A-Za-z0-9А-Яа-яЁё_]{3,16}$/;
const AB = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const MAX_PLAYERS = 8;

let db = { users: {} }, dirty = false, saving = false;
async function load() {
  try {
    if (UP) { const r = await fetch(UP + '/get/bl3d', { headers: { Authorization: 'Bearer ' + UT } }); const j = await r.json(); if (j.result) db = JSON.parse(j.result); }
    else if (fs.existsSync(FILE)) db = JSON.parse(fs.readFileSync(FILE, 'utf8'));
  } catch (e) { console.error('Не удалось загрузить данные:', e.message); }
  if (!db.users) db.users = {};
}
async function flush() {
  if (!dirty || saving) return; dirty = false; saving = true;
  try {
    const s = JSON.stringify(db);
    if (UP) await fetch(UP + '/set/bl3d', { method: 'POST', headers: { Authorization: 'Bearer ' + UT }, body: s });
    else fs.writeFileSync(FILE, s);
  } catch (e) { dirty = true; console.error('Не удалось сохранить:', e.message); }
  saving = false;
}
const touch = () => { dirty = true; };
setInterval(flush, 3000);
for (const sig of ['SIGTERM', 'SIGINT']) process.on(sig, async () => { await flush(); process.exit(0); });

const key = n => String(n).toLowerCase();
const online = new Map();   // key -> Set(ws)
const rooms = new Map();    // code -> {code,seed,members:Map(key->ws),edits:Map}
const fails = new Map();    // ip|nick -> {n,t}
const regs = new Map();     // ip -> {n,t}

const sendWs = (ws, o) => { if (ws.readyState === 1) ws.send(JSON.stringify(o)); };
const sendKey = (k, o) => { const s = online.get(k); if (s) s.forEach(w => sendWs(w, o)); };
const er = (ws, w, m) => sendWs(ws, { t: 'err', w, m });
const okm = (ws, w, m) => sendWs(ws, { t: 'ok', w, m });
const roomOf = k => { const s = online.get(k); if (!s) return null; for (const w of s) if (w.room) return w.room; return null; };
const nickOf = k => db.users[k] && db.users[k].nick;

function flOf(k) {
  const u = db.users[k];
  return {
    t: 'fl',
    friends: u.fr.map(f => { const x = db.users[f]; return x ? { nick: x.nick, col: x.col, on: online.has(f), room: roomOf(f) } : null; }).filter(Boolean),
    inReq: u.inq.map(nickOf).filter(Boolean),
    outReq: u.outq.map(nickOf).filter(Boolean)
  };
}
const pushFl = k => { if (online.has(k) && db.users[k]) sendKey(k, flOf(k)); };
function pushFriends(k) { const u = db.users[k]; if (!u) return; pushFl(k); u.fr.forEach(pushFl); }

/* ---------- аккаунты ---------- */
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
function throttled(map, id, max, ms) {
  const now = Date.now(), r = map.get(id);
  if (!r || now - r.t > ms) return false;
  return r.n >= max;
}
function bump(map, id, ms) { const now = Date.now(), r = map.get(id); if (!r || now - r.t > ms) map.set(id, { n: 1, t: now }); else r.n++; }

function authOk(ws, u) {
  const k = key(u.nick);
  const old = online.get(k);
  if (old) for (const o of [...old]) if (o !== ws) { er(o, 'auth', 'Вход выполнен с другого устройства'); dropAuth(o); sendWs(o, { t: 'noauth' }); }
  ws.key = k;
  if (!online.has(k)) online.set(k, new Set());
  online.get(k).add(ws);
  const secret = crypto.randomBytes(24).toString('hex');
  u.tok.push(sha(secret)); while (u.tok.length > 5) u.tok.shift(); touch();
  sendWs(ws, Object.assign(flOf(k), { t: 'auth', nick: u.nick, col: u.col, token: k + ':' + secret }));
  pushFriends(k);
}
function dropAuth(ws) {
  const k = ws.key; if (!k) return;
  leaveRoom(ws);
  const s = online.get(k); if (s) { s.delete(ws); if (!s.size) online.delete(k); }
  ws.key = null; pushFriends(k);
}
async function hashPass(pass, salt) { return (await scrypt(pass, salt, 32)).toString('hex'); }

async function reg(ws, m) {
  const nick = String(m.nick || '').trim(), pass = String(m.pass || '');
  if (!NICK.test(nick)) return er(ws, 'auth', 'Ник: 3–16 символов, буквы, цифры и _');
  if (pass.length < 6 || pass.length > 64) return er(ws, 'auth', 'Пароль: от 6 до 64 символов');
  if (throttled(regs, ws.ip, 10, 3600e3)) return er(ws, 'auth', 'Слишком много регистраций, попробуй позже');
  const k = key(nick);
  if (db.users[k]) return er(ws, 'auth', 'Этот ник уже занят');
  bump(regs, ws.ip, 3600e3);
  const salt = crypto.randomBytes(16).toString('hex'), hash = await hashPass(pass, salt);
  if (db.users[k]) return er(ws, 'auth', 'Этот ник уже занят');
  const u = db.users[k] = { nick, col: Math.max(0, Math.min(7, m.col | 0)), salt, hash, tok: [], fr: [], inq: [], outq: [] };
  touch(); authOk(ws, u);
}
async function login(ws, m) {
  const nick = String(m.nick || '').trim(), pass = String(m.pass || ''), k = key(nick), fk = ws.ip + '|' + k;
  if (throttled(fails, fk, 8, 600e3)) return er(ws, 'auth', 'Слишком много попыток. Подожди 10 минут');
  const u = db.users[k];
  const hash = await hashPass(pass.slice(0, 64), u ? u.salt : 'x'.repeat(32));
  if (!u || !crypto.timingSafeEqual(Buffer.from(hash, 'hex'), Buffer.from(u.hash, 'hex'))) {
    bump(fails, fk, 600e3); return er(ws, 'auth', 'Неверный ник или пароль');
  }
  fails.delete(fk); authOk(ws, u);
}
function resume(ws, m) {
  const tk = String(m.token || ''), i = tk.indexOf(':'), k = tk.slice(0, i), u = db.users[k];
  if (i < 1 || !u || !u.tok.includes(sha(tk.slice(i + 1)))) return sendWs(ws, { t: 'noauth' });
  u.tok = u.tok.filter(x => x !== sha(tk.slice(i + 1))); // токен одноразовый: authOk выдаст новый
  authOk(ws, u);
}

/* ---------- друзья ---------- */
const rm = (arr, x) => { const i = arr.indexOf(x); if (i >= 0) arr.splice(i, 1); };
function makeFriends(a, b) {
  const A = db.users[a], B = db.users[b];
  rm(A.inq, b); rm(A.outq, b); rm(B.inq, a); rm(B.outq, a);
  if (!A.fr.includes(b)) A.fr.push(b); if (!B.fr.includes(a)) B.fr.push(a);
  touch(); pushFl(a); pushFl(b);
  sendKey(a, { t: 'note', m: 'Вы с ' + B.nick + ' теперь друзья' }); sendKey(b, { t: 'note', m: 'Вы с ' + A.nick + ' теперь друзья' });
}

/* ---------- комнаты ---------- */
function bcast(r, o, except) { r.members.forEach((w, k) => { if (k !== except) sendWs(w, o); }); }
function leaveRoom(ws) {
  const c = ws.room; if (!c) return; ws.room = null;
  const r = rooms.get(c); if (!r) return;
  if (r.members.get(ws.key) === ws) { r.members.delete(ws.key); bcast(r, { t: 'pl', k: ws.key }); }
  if (!r.members.size) rooms.delete(c);
  pushFriends(ws.key);
}
function enter(ws, r) {
  const k = ws.key, players = [];
  r.members.forEach((w, pk) => players.push({ k: pk, n: nickOf(pk), c: db.users[pk].col, p: w.pos || null }));
  r.members.set(k, ws); ws.room = r.code;
  sendWs(ws, { t: 'room', code: r.code, seed: r.seed, players });
  const all = []; r.edits.forEach((v, kk) => { const p = kk.split(',').map(Number); all.push([p[0], p[1], p[2], v]); });
  for (let i = 0; i < all.length; i += 400) sendWs(ws, { t: 'sync', d: all.slice(i, i + 400) });
  bcast(r, { t: 'pj', k, n: nickOf(k), c: db.users[k].col }, k);
  pushFriends(k);
}
const int = (v, a, b) => Number.isInteger(v) && v >= a && v <= b;
const num = (v, a, b) => typeof v === 'number' && isFinite(v) && v >= a && v <= b;

async function handle(ws, m) {
  if (m.t === 'reg') return reg(ws, m);
  if (m.t === 'login') return login(ws, m);
  if (m.t === 'resume') return resume(ws, m);
  const k = ws.key; if (!k) return;
  const u = db.users[k]; if (!u) return;
  switch (m.t) {
    case 'logout': u.tok = []; touch(); dropAuth(ws); sendWs(ws, { t: 'noauth' }); break;
    case 'col': u.col = Math.max(0, Math.min(7, m.c | 0)); touch(); pushFriends(k); break;
    case 'fadd': {
      const t = key(String(m.nick || '').trim()), v = db.users[t];
      if (!v) return er(ws, 'fr', 'Игрок с таким ником не найден');
      if (t === k) return er(ws, 'fr', 'Это ты 🙂');
      if (u.fr.includes(t)) return er(ws, 'fr', 'Уже в друзьях');
      if (u.inq.includes(t)) { makeFriends(k, t); return okm(ws, 'fr', 'Друг добавлен ✓'); }
      if (!u.outq.includes(t)) {
        if (v.inq.length >= 50 || u.outq.length >= 50) return er(ws, 'fr', 'Слишком много запросов');
        u.outq.push(t); v.inq.push(k); touch();
        sendKey(t, { t: 'note', m: u.nick + ' хочет в друзья' });
      }
      pushFl(k); pushFl(t); okm(ws, 'fr', 'Запрос отправлен. Друг увидит его в списке'); break;
    }
    case 'facc': { const t = key(String(m.nick || '')); if (u.inq.includes(t) && db.users[t]) makeFriends(k, t); break; }
    case 'fdec': case 'frm': {
      const t = key(String(m.nick || '')), v = db.users[t]; if (!v) break;
      rm(u.inq, t); rm(u.outq, t); rm(v.inq, k); rm(v.outq, k);
      if (m.t === 'frm') { rm(u.fr, t); rm(v.fr, k); }
      touch(); pushFl(k); pushFl(t); break;
    }
    case 'inv': {
      const t = key(String(m.nick || ''));
      if (!u.fr.includes(t)) return er(ws, 'fr', 'Это не твой друг');
      if (!ws.room) return er(ws, 'room', 'Сначала создай игру или зайди в чужую');
      if (!online.has(t)) return er(ws, 'fr', 'Друга нет в сети');
      sendKey(t, { t: 'inv', from: u.nick, room: ws.room }); okm(ws, 'fr', 'Приглашение отправлено'); break;
    }
    case 'host': {
      leaveRoom(ws);
      let code; do { code = ''; for (let i = 0; i < 5; i++) code += AB[crypto.randomInt(AB.length)]; } while (rooms.has(code));
      const r = { code, seed: crypto.randomInt(2e6, 1e9), members: new Map(), edits: new Map() };
      rooms.set(code, r); enter(ws, r); break;
    }
    case 'join': {
      const code = String(m.code || '').toUpperCase().replace(/[^A-Z0-9]/g, ''), r = rooms.get(code);
      if (!r) return er(ws, 'room', 'Игра с таким кодом не найдена');
      if (r.members.size >= MAX_PLAYERS && !r.members.has(k)) return er(ws, 'room', 'В игре нет свободных мест');
      leaveRoom(ws); if (!rooms.has(code)) return er(ws, 'room', 'Игра с таким кодом не найдена');
      enter(ws, r); break;
    }
    case 'leave': leaveRoom(ws); break;
    case 'blk': {
      const r = rooms.get(ws.room), d = m.d; if (!r || !Array.isArray(d) || d.length !== 4) return;
      if (!int(d[0], 0, 511) || !int(d[1], 0, 39) || !int(d[2], 0, 511) || !int(d[3], 0, 255)) return;
      if (r.edits.size < 300000 || r.edits.has(d.slice(0, 3).join(','))) r.edits.set(d.slice(0, 3).join(','), d[3]);
      bcast(r, { t: 'blk', d }, k); break;
    }
    case 'pos': {
      const r = rooms.get(ws.room), d = m.d; if (!r || !d || typeof d !== 'object') return;
      const now = Date.now(); if (now - (ws.lastPos || 0) < 40) return; ws.lastPos = now;
      if (!num(d.x, 0, 512) || !num(d.y, -20, 60) || !num(d.z, 0, 512) || !num(d.r, -20, 20)) return;
      ws.pos = { x: d.x, y: d.y, z: d.z, r: d.r };
      bcast(r, { t: 'pos', k, d: ws.pos }, k); break;
    }
  }
}

const server = http.createServer((q, s) => { s.writeHead(200, { 'content-type': 'text/plain; charset=utf-8' }); s.end('Blocks 3D server OK'); });
const wss = new WebSocketServer({ server, maxPayload: 64 * 1024 });
wss.on('connection', (ws, req) => {
  ws.ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
  ws.alive = true; ws.tok = 200; ws.tt = Date.now(); ws.drops = 0;
  ws.on('pong', () => { ws.alive = true; });
  ws.on('message', async raw => {
    const now = Date.now(); ws.tok = Math.min(200, ws.tok + (now - ws.tt) * 0.1); ws.tt = now;     // ~100 сообщений в секунду
    if (ws.tok < 1) { if (++ws.drops > 500) ws.terminate(); return; }
    ws.tok--;
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m !== 'object') return;
    if (m.t === 'ping') { try { ws.send(JSON.stringify({ t: 'pong', ts: m.ts })); } catch {} return; }
    try { await handle(ws, m); } catch (e) { console.error(e); }
  });
  ws.on('close', () => dropAuth(ws));
  ws.on('error', () => {});
});
setInterval(() => { wss.clients.forEach(ws => { if (!ws.alive) return ws.terminate(); ws.alive = false; try { ws.ping(); } catch {} }); }, 30000);

load().then(() => server.listen(PORT, () => console.log('Сервер запущен на порту', PORT)));
