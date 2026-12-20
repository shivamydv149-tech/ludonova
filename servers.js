const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const app = express();
const server = http.createServer(app);
const io = new Server(server, { cors: { origin: '*' } });

app.use(express.json({ limit: '6mb' }));

const PORT = process.env.PORT || 3000;
const DB_FILE = path.join(__dirname, 'data.json');
const UPLOADS_DIR = path.join(__dirname, 'uploads');

if (!fs.existsSync(UPLOADS_DIR)) {
  fs.mkdirSync(UPLOADS_DIR, { recursive: true });
}
app.use('/uploads', express.static(UPLOADS_DIR));

const ADMIN_USER = process.env.ADMIN_USER || 'admin';
const ADMIN_PASS = process.env.ADMIN_PASS || 'umpire123';
const adminTokens = new Set();
const settlingMatches = new Set();

const ENTRY_TIERS = [10, 20, 50, 100, 200, 300, 500, 1000, 5000];
const HOME_BONUS_PER_GOTI = 56;
const MAX_TURNS_25 = 25;
const FIVE_MIN_MS = 5 * 60 * 1000;
const MATCHMAKING_TIMEOUT_MS = 60 * 1000;
const STALE_MATCH_MS = 30 * 60 * 1000; // active match 30 min se zyada atka to auto settle
const TURN_TIMEOUT_MS = 15 * 1000;     // har turn ke liye 15 second
const MAX_SKIPS = 3;                   // 25 Turn / 5 Minute mode mein har player ke 3 skip
const TIMED_MODES = ['25_turn', '5_minute'];

const defaultData = {
  settings: {
    minDeposit: 10,
    maxDeposit: 10000,
    minWithdraw: 100,
    maxWithdraw: 5000,
    winnerPercent: 95,
    commissionPercent: 5,
    referralPercent: 2,
    upiId: 'umpireludo@upi',
    qrImage: '',
    telegramUrl: 'https://t.me/umpireludo_help'
  },
  users: [],
  deposits: [],
  withdrawals: [],
  matches: [],
  passwordRequests: []
};

function readDB() {
  if (!fs.existsSync(DB_FILE)) {
    fs.writeFileSync(DB_FILE, JSON.stringify(defaultData, null, 2));
  }
  const parsed = JSON.parse(fs.readFileSync(DB_FILE, 'utf8'));
  return {
    ...defaultData,
    ...parsed,
    settings: { ...defaultData.settings, ...(parsed.settings || {}) }
  };
}

function writeDB(data) {
  fs.writeFileSync(DB_FILE, JSON.stringify(data, null, 2));
}

// User object se password hata deta hai (frontend ko kabhi password nahi bhejna)
const safeUser = ({ password, ...rest }) => rest;

function saveBase64Image(input, prefix) {
  if (!input || typeof input !== 'string') return '';
  if (!input.startsWith('data:image/')) return input.trim();

  const match = input.match(/^data:image\/(png|jpeg|jpg|webp|gif);base64,(.+)$/);
  if (!match) return '';

  const ext = match[1] === 'jpeg' ? 'jpg' : match[1];
  const fileName = `${prefix}-${Date.now()}-${crypto.randomBytes(4).toString('hex')}.${ext}`;
  const filePath = path.join(UPLOADS_DIR, fileName);

  fs.writeFileSync(filePath, Buffer.from(match[2], 'base64'));
  return `/uploads/${fileName}`;
}

function calculateScore(stepsMoved = 0, gotisHome = 0) {
  const steps = Math.max(0, Number(stepsMoved) || 0);
  const homes = Math.max(0, Math.min(4, Number(gotisHome) || 0));
  return steps * 1 + homes * HOME_BONUS_PER_GOTI;
}

// serverNow bhejte hain taaki phone ka clock galat ho to bhi timer sahi dikhe
function withNow(match) {
  return { ...match, serverNow: Date.now() };
}

function emitMatchUpdate(match) {
  io.to(`match:${match.id}`).emit('match:update', withNow(match));
  io.emit('matches:mode', { mode: match.mode, match });
}

function isTimed(match) {
  return TIMED_MODES.includes(match.mode);
}

function resetTurnTimer(match, userId) {
  match.turnDeadlines = match.turnDeadlines || {};
  match.turnDeadlines[userId] = Date.now() + TURN_TIMEOUT_MS;
}

// Match start hote hi dono players ke skip 0 aur 15 sec ka timer (+3 sec countdown)
function initTimers(match) {
  match.skips = { [match.creatorId]: 0, [match.joinerId]: 0 };
  match.turnDeadlines = {};
  if (isTimed(match)) {
    const startAt = Date.now() + 3000;
    match.turnDeadlines[match.creatorId] = startAt + TURN_TIMEOUT_MS;
    match.turnDeadlines[match.joinerId] = startAt + TURN_TIMEOUT_MS;
  }
}

// Ek skip use karo: skip count +1, 25 Turn mode mein ek turn bhi count hota hai
function applySkip(match, userId) {
  match.skips = match.skips || {};
  match.scores = match.scores || {};
  match.skips[userId] = (match.skips[userId] || 0) + 1;
  const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  if (match.mode === '25_turn') {
    prev.turnsPlayed = Math.min(MAX_TURNS_25, (prev.turnsPlayed || 0) + 1);
  }
  match.scores[userId] = prev;
  resetTurnTimer(match, userId);
}

function settleIfTurnsDone(db, match) {
  if (match.mode !== '25_turn' || match.status !== 'active') return null;
  const c = match.scores?.[match.creatorId]?.turnsPlayed || 0;
  const j = match.scores?.[match.joinerId]?.turnsPlayed || 0;
  if (c >= MAX_TURNS_25 && j >= MAX_TURNS_25) return settleMatchAutomatic(db, match);
  return null;
}

// Koi player leave kare (ya skips khatam ho jayein) to opponent winner
function forfeitMatch(db, match, leaverId, reason) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) return null;
  settlingMatches.add(match.id);
  try {
    const winnerId = leaverId === match.creatorId ? match.joinerId : match.creatorId;
    const winner = db.users.find(u => u.id === winnerId);
    if (!winner) return null;
    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    winner.balance += prize;
    match.status = 'completed';
    match.winnerId = winnerId;
    match.loserId = leaverId;
    match.winnerPrize = prize;
    match.leftBy = leaverId;
    match.leaveReason = reason; // 'manual' ya 'skips'
    match.settledAt = new Date().toISOString();
    return { outcome: 'forfeit', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

// Har second chalta hai: 15 sec nikal gaye to auto skip, skips khatam to auto leave
function processTurnTimeouts(db, match) {
  if (match.status !== 'active' || !isTimed(match) || !match.turnDeadlines) return false;
  const now = Date.now();
  let changed = false;
  for (const uid of [match.creatorId, match.joinerId]) {
    const sc = match.scores?.[uid] || { turnsPlayed: 0 };
    if (match.mode === '25_turn' && sc.turnsPlayed >= MAX_TURNS_25) continue;
    const deadline = match.turnDeadlines[uid];
    if (!deadline || now < deadline) continue;
    const used = match.skips?.[uid] || 0;
    if (used >= MAX_SKIPS) {
      forfeitMatch(db, match, uid, 'skips');
      return true;
    }
    applySkip(match, uid);
    changed = true;
  }
  if (changed) settleIfTurnsDone(db, match);
  return changed;
}

function settleMatchAutomatic(db, match) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) {
    return null;
  }
  settlingMatches.add(match.id);

  try {
    const creator = db.users.find(u => u.id === match.creatorId);
    const joiner = db.users.find(u => u.id === match.joinerId);
    if (!creator || !joiner) return null;

    const scores = match.scores || {};
    const cScore = scores[match.creatorId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const jScore = scores[match.joinerId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };

    let winnerId = null;
    if (match.mode === 'classic_4goti') {
      if (cScore.gotisHome >= 4 && jScore.gotisHome < 4) winnerId = match.creatorId;
      else if (jScore.gotisHome >= 4 && cScore.gotisHome < 4) winnerId = match.joinerId;
      else if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    } else {
      if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    }

    if (!winnerId) {
      creator.balance += match.entryFee;
      joiner.balance += match.entryFee;
      match.status = 'refunded_draw';
      match.winnerId = null;
      match.loserId = null;
      match.settledAt = new Date().toISOString();
      return { outcome: 'draw', refunded: match.entryFee };
    }

    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    const winner = winnerId === creator.id ? creator : joiner;
    const loser = winnerId === creator.id ? joiner : creator;
    winner.balance += prize;
    match.status = 'completed';
    match.winnerId = winner.id;
    match.loserId = loser.id;
    match.winnerPrize = prize;
    match.settledAt = new Date().toISOString();
    return { outcome: 'win', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

function expireOpenMatches(db) {
  const expired = [];
  const now = Date.now();
  for (const match of db.matches) {
    if (match.status === 'open' && match.createdAt) {
      if (now - new Date(match.createdAt).getTime() >= MATCHMAKING_TIMEOUT_MS) {
        const creator = db.users.find(u => u.id === match.creatorId);
        if (creator) creator.balance += match.entryFee;
        match.status = 'expired_refunded';
        match.settledAt = new Date().toISOString();
        expired.push(match);
      }
    }
  }
  return expired;
}

function requireAdmin(req, res, next) {
  const token = req.headers['x-admin-token'];
  if (!token || !adminTokens.has(token)) {
    return res.status(401).json({ error: 'Admin login required' });
  }
  next();
}

// ---------- SOCKET.IO ----------
io.on('connection', (socket) => {
  socket.on('match:join_room', (matchId) => {
    if (!matchId) return;
    socket.join(`match:${matchId}`);
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (match) socket.emit('match:update', withNow(match));
  });

  // Skip Turn button: 3 skip milte hain (25 Turn / 5 Minute mode)
  socket.on('match:skip', (payload = {}, cb) => {
    const { matchId, userId } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') {
      return cb && cb({ error: 'Match active nahi hai' });
    }
    if (![match.creatorId, match.joinerId].includes(userId)) {
      return cb && cb({ error: 'Aap is match ke player nahi hain' });
    }
    if (!isTimed(match)) {
      return cb && cb({ error: 'Is mode mein skip nahi hota' });
    }
    if ((match.skips?.[userId] || 0) >= MAX_SKIPS) {
      return cb && cb({ error: 'Aapke 3 skip khatam ho gaye' });
    }
    applySkip(match, userId);
    const settlement = settleIfTurnsDone(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match), settlement });
  });

  socket.on('match:score', (payload = {}, cb) => {
    const { matchId, userId, stepsMoved, gotisHome, turnsPlayed, finishClassic } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') {
      return cb && cb({ error: 'Match active nahi hai' });
    }
    if (![match.creatorId, match.joinerId].includes(userId)) {
      return cb && cb({ error: 'Aap is match ke player nahi hain' });
    }

    match.scores = match.scores || {};
    const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const nextSteps = stepsMoved !== undefined ? Math.max(0, Number(stepsMoved) || 0) : prev.stepsMoved;
    const nextHomes = gotisHome !== undefined ? Math.max(0, Math.min(4, Number(gotisHome) || 0)) : prev.gotisHome;
    const nextTurns = turnsPlayed !== undefined ? Math.max(0, Number(turnsPlayed) || 0) : prev.turnsPlayed;

    match.scores[userId] = {
      stepsMoved: nextSteps,
      gotisHome: nextHomes,
      turnsPlayed: nextTurns,
      totalScore: calculateScore(nextSteps, nextHomes)
    };

    // Sirf asli progress par timer reset hota hai (bar-bar same score bhejkar timer rokna allowed nahi)
    const progressed = nextSteps > prev.stepsMoved || nextHomes > prev.gotisHome || nextTurns > prev.turnsPlayed;
    if (progressed && isTimed(match)) resetTurnTimer(match, userId);

    const cTurns = match.scores[match.creatorId]?.turnsPlayed || 0;
    const jTurns = match.scores[match.joinerId]?.turnsPlayed || 0;
    const elapsed = match.startedAt ? Date.now() - new Date(match.startedAt).getTime() : 0;

    let settlement = null;
    const shouldSettle =
      (match.mode === '25_turn' && cTurns >= MAX_TURNS_25 && jTurns >= MAX_TURNS_25) ||
      (match.mode === '5_minute' && elapsed >= FIVE_MIN_MS) ||
      (match.mode === 'classic_4goti' && (finishClassic || nextHomes >= 4));

    if (shouldSettle) {
      settlement = settleMatchAutomatic(db, match);
    }

    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match), settlement });
  });
});

// ---------- USER APIs ----------
app.get('/api/settings', (req, res) => res.json(readDB().settings));

app.post('/api/register', (req, res) => {
  const { name, phone, password, referralCode } = req.body;
  if (!name || !phone || !password) {
    return res.status(400).json({ error: 'Name, mobile aur password zaroori hai' });
  }
  const db = readDB();
  const cleanPhone = String(phone).trim();
  if (db.users.some(u => u.phone === cleanPhone)) {
    return res.status(400).json({ error: 'Ye mobile number pehle se registered hai' });
  }
  const refCode = (referralCode || '').trim().toUpperCase();
  const validRef = refCode && db.users.some(u => u.referralCode === refCode) ? refCode : null;

  const user = {
    id: 'U' + Date.now(),
    name: String(name).trim(),
    phone: cleanPhone,
    password: String(password),
    avatar: '',
    balance: 0,
    referralCode: 'UL' + Math.floor(1000 + Math.random() * 9000),
    referredBy: validRef,
    referralEarnings: 0,
    blocked: false
  };
  db.users.push(user);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/login', (req, res) => {
  const { phone, password } = req.body;
  const db = readDB();
  const user = db.users.find(
    u => u.phone === String(phone || '').trim() && u.password === String(password || '')
  );
  if (!user) return res.status(401).json({ error: 'Galat mobile number ya password' });
  if (user.blocked) return res.status(403).json({ error: 'Account admin ne block kiya hai' });
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/forgot-password', (req, res) => {
  const { phone, note } = req.body;
  const cleanPhone = String(phone || '').trim();
  if (!cleanPhone) return res.status(400).json({ error: 'Mobile number dalein' });
  const db = readDB();
  const reqItem = {
    id: 'P' + Date.now(),
    phone: cleanPhone,
    note: String(note || '').trim(),
    status: 'pending',
    createdAt: new Date().toISOString()
  };
  db.passwordRequests.unshift(reqItem);
  writeDB(db);
  res.json({ success: true, request: reqItem, telegramUrl: db.settings.telegramUrl });
});

app.get('/api/user/:id', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const referralsCount = db.users.filter(u => u.referredBy === user.referralCode).length;
  res.json({ ...safeUser(user), referralsCount });
});

app.post('/api/user/:id/profile', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });

  if (typeof req.body.name === 'string' && req.body.name.trim()) {
    user.name = req.body.name.trim();
  }
  if (typeof req.body.avatar === 'string' && req.body.avatar) {
    user.avatar = saveBase64Image(req.body.avatar, `avatar-${user.id}`);
  }
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.get('/api/user/:id/history', (req, res) => {
  const db = readDB();
  const uid = req.params.id;
  res.json({
    deposits: db.deposits.filter(d => d.userId === uid),
    withdrawals: db.withdrawals.filter(w => w.userId === uid),
    games: db.matches.filter(m => m.creatorId === uid || m.joinerId === uid)
  });
});

app.post('/api/deposits', (req, res) => {
  const { userId, amount, utr } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUtr = String(utr || '').trim().toUpperCase();

  if (!Number.isFinite(numAmount)) {
    return res.status(400).json({ error: 'Sahi amount dalein' });
  }
  if (numAmount < db.settings.minDeposit || numAmount > db.settings.maxDeposit) {
    return res.status(400).json({
      error: `Deposit ₹${db.settings.minDeposit} se ₹${db.settings.maxDeposit} ke beech hona chahiye`
    });
  }
  if (!cleanUtr || cleanUtr.length < 6) return res.status(400).json({ error: 'Sahi UTR dalein' });
  if (db.deposits.some(d => d.utr === cleanUtr)) return res.status(400).json({ error: 'Ye UTR pehle hi use ho chuka hai' });
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });

  const dep = {
    id: 'D' + Date.now(),
    userId,
    name: user.name,
    phone: user.phone,
    amount: numAmount,
    utr: cleanUtr,
    status: 'pending',
    createdAt: new Date().toISOString()
  };
  db.deposits.unshift(dep);
  writeDB(db);
  res.json({ success: true, deposit: dep });
});

app.post('/api/withdrawals', (req, res) => {
  const { userId, amount, upiId } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUpi = String(upiId || '').trim();
  const user = db.users.find(u => u.id === userId);

  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (user.blocked) return res.status(403).json({ error: 'Account inactive' });
  if (!Number.isFinite(numAmount)) {
    return res.status(400).json({ error: 'Sahi amount dalein' });
  }
  if (numAmount < db.settings.minWithdraw || numAmount > db.settings.maxWithdraw) {
    return res.status(400).json({
      error: `Withdrawal ₹${db.settings.minWithdraw} se ₹${db.settings.maxWithdraw} ke beech hona chahiye`
    });
  }
  if (!cleanUpi || !cleanUpi.includes('@')) return res.status(400).json({ error: 'Sahi UPI ID dalein' });
  if (user.balance < numAmount) return res.status(400).json({ error: 'Wallet mein paryapt coins nahi hain' });

  user.balance -= numAmount;
  const wd = {
    id: 'W' + Date.now(),
    userId,
    name: user.name,
    phone: user.phone,
    amount: numAmount,
    upiId: cleanUpi,
    status: 'pending',
    createdAt: new Date().toISOString()
  };
  db.withdrawals.unshift(wd);
  writeDB(db);
  res.json({ success: true, withdrawal: wd, balance: user.balance });
});

app.get('/api/matches', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) {
    writeDB(db);
    expired.forEach(emitMatchUpdate);
  }
  const mode = req.query.mode;
  const list = mode ? db.matches.filter(m => m.mode === mode) : db.matches;
  res.json(list);
});

app.get('/api/matches/:id', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) {
    writeDB(db);
    expired.forEach(emitMatchUpdate);
  }
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  res.json({ match: withNow(match) });
});

app.post('/api/matches', (req, res) => {
  const { userId, mode, entryFee, roomCode } = req.body;
  if (!['classic_4goti', '25_turn', '5_minute'].includes(mode)) {
    return res.status(400).json({ error: 'Invalid game mode' });
  }
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) expired.forEach(emitMatchUpdate);

  const fee = Number(entryFee);
  if (!ENTRY_TIERS.includes(fee)) {
    return res.status(400).json({ error: 'Allowed entry: 10, 20, 50, 100, 200, 300, 500, 1000, 5000' });
  }
  const user = db.users.find(u => u.id === userId);
  if (!user || user.blocked) return res.status(403).json({ error: 'Account inactive' });
  if (user.balance < fee) return res.status(400).json({ error: 'Balance kam hai' });

  user.balance -= fee;
  const pool = fee * 2;
  const winnerPrize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const match = {
    id: 'M' + Date.now(),
    mode,
    entryFee: fee,
    pool,
    winnerPrize,
    roomCode: String(roomCode || '').trim(),
    creatorId: userId,
    creatorName: user.name,
    creatorAvatar: user.avatar || '',
    joinerId: null,
    joinerName: null,
    joinerAvatar: '',
    status: 'open',
    winnerId: null,
    loserId: null,
    startedAt: null,
    scores: {
      [userId]: { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 }
    },
    createdAt: new Date().toISOString()
  };
  db.matches.unshift(match);
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

app.post('/api/matches/:id/join', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) expired.forEach(emitMatchUpdate);

  const match = db.matches.find(m => m.id === req.params.id);
  const user = db.users.find(u => u.id === userId);
  if (!match || match.status !== 'open' || match.creatorId === userId) {
    return res.status(400).json({ error: 'Match join nahi ho sakta' });
  }
  if (!user || user.blocked || user.balance < match.entryFee) {
    return res.status(400).json({ error: 'Balance kam hai' });
  }

  user.balance -= match.entryFee;
  match.joinerId = userId;
  match.joinerName = user.name;
  match.joinerAvatar = user.avatar || '';
  match.status = 'active';
  match.startedAt = new Date().toISOString();
  match.scores = match.scores || {};
  match.scores[userId] = { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  initTimers(match);
  writeDB(db);

  io.to(`match:${match.id}`).emit('match:countdown', { matchId: match.id, seconds: 3 });
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

// Leave / Cancel: active match mein leave = opponent winner, open match mein cancel = refund
app.post('/api/matches/:id/leave', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  if (![match.creatorId, match.joinerId].includes(userId)) {
    return res.status(403).json({ error: 'Aap is match ke player nahi hain' });
  }

  if (match.status === 'open') {
    const creator = db.users.find(u => u.id === match.creatorId);
    if (creator) creator.balance += match.entryFee;
    match.status = 'cancelled_refunded';
    match.settledAt = new Date().toISOString();
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), balance: creator ? creator.balance : 0 });
  }

  if (match.status === 'active') {
    const result = forfeitMatch(db, match, userId, 'manual');
    if (!result) return res.status(400).json({ error: 'Match leave nahi ho paya' });
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), result });
  }

  res.status(400).json({ error: 'Match pehle hi khatam ho chuka hai' });
});

// ---------- ADMIN APIs ----------
app.post('/api/admin/login', (req, res) => {
  if (req.body.username === ADMIN_USER && req.body.password === ADMIN_PASS) {
    const token = crypto.randomBytes(16).toString('hex');
    adminTokens.add(token);
    return res.json({ success: true, token });
  }
  res.status(401).json({ error: 'Galat admin credentials' });
});

app.get('/api/admin/data', requireAdmin, (req, res) => res.json(readDB()));

app.post('/api/admin/users/:id/wallet', requireAdmin, (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const delta = Number(req.body.delta || 0);
  if (!Number.isFinite(delta)) return res.status(400).json({ error: 'Invalid amount' });
  user.balance = Math.max(0, user.balance + delta);
  if (typeof req.body.blocked === 'boolean') user.blocked = req.body.blocked;
  writeDB(db);
  res.json({ success: true, balance: user.balance });
});

app.post('/api/admin/password-requests/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const item = db.passwordRequests.find(p => p.id === req.params.id);
  if (!item) return res.status(404).json({ error: 'Request nahi mili' });
  const user = db.users.find(u => u.phone === item.phone);
  if (user && req.body.newPassword) user.password = String(req.body.newPassword).trim();
  item.status = 'resolved';
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/deposits/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const dep = db.deposits.find(d => d.id === req.params.id);
  if (!dep || dep.status !== 'pending') return res.status(400).json({ error: 'Invalid deposit' });
  dep.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (dep.status === 'approved') {
    const user = db.users.find(u => u.id === dep.userId);
    if (user) {
      user.balance += dep.amount;
      if (user.referredBy) {
        const ref = db.users.find(u => u.referralCode === user.referredBy);
        if (ref) {
          const bonus = Math.floor((dep.amount * db.settings.referralPercent) / 100);
          ref.balance += bonus;
          ref.referralEarnings = (ref.referralEarnings || 0) + bonus;
        }
      }
    }
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/withdrawals/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const wd = db.withdrawals.find(w => w.id === req.params.id);
  if (!wd || wd.status !== 'pending') return res.status(400).json({ error: 'Invalid withdrawal' });
  wd.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (wd.status === 'rejected') {
    const user = db.users.find(u => u.id === wd.userId);
    if (user) user.balance += wd.amount;
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/matches/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match || match.status !== 'active') return res.status(400).json({ error: 'Match active nahi hai' });
  const pool = match.entryFee * 2;
  const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const winner = db.users.find(u => u.id === req.body.winnerId);
  if (!winner) return res.status(404).json({ error: 'Winner nahi mila' });
  winner.balance += prize;
  match.winnerId = winner.id;
  match.loserId = match.creatorId === winner.id ? match.joinerId : match.creatorId;
  match.winnerPrize = prize;
  match.status = 'completed';
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, prize });
});

app.post('/api/admin/settings', requireAdmin, (req, res) => {
  const db = readDB();
  const winPct = Number(req.body.winnerPercent ?? db.settings.winnerPercent);
  let savedQr = db.settings.qrImage;
  if (typeof req.body.qrImage === 'string' && req.body.qrImage.trim()) {
    savedQr = saveBase64Image(req.body.qrImage, 'admin-qr');
  }
  db.settings = {
    ...db.settings,
    ...req.body,
    qrImage: savedQr,
    minDeposit: 10,
    maxDeposit: 10000,
    minWithdraw: 100,
    maxWithdraw: 5000,
    winnerPercent: winPct,
    commissionPercent: 100 - winPct,
    referralPercent: 2
  };
  writeDB(db);
  res.json({ success: true, settings: db.settings });
});

setInterval(() => {
  const db = readDB();
  let changed = false;
  const expired = expireOpenMatches(db);
  if (expired.length) {
    changed = true;
    expired.forEach(emitMatchUpdate);
  }
  for (const match of db.matches) {
    if (match.status !== 'active' || !match.startedAt) continue;
    const elapsed = Date.now() - new Date(match.startedAt).getTime();
    const limit = match.mode === '5_minute' ? FIVE_MIN_MS : STALE_MATCH_MS;
    if (elapsed >= limit) {
      if (settleMatchAutomatic(db, match)) {
        changed = true;
        emitMatchUpdate(match);
      }
      continue;
    }
    if (processTurnTimeouts(db, match)) {
      changed = true;
      emitMatchUpdate(match);
    }
  }
  if (changed) writeDB(db);
}, 1000);

// ---------- USER APP ----------
app.get('/', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>UmpireLudo</title>
<style>
*{box-sizing:border-box}body{margin:0;font-family:system-ui,sans-serif;background:#0b1120;color:#f8fafc;padding-bottom:74px}
.wrap{max-width:640px;margin:auto;padding:12px}
.topbar{position:sticky;top:0;z-index:20;display:flex;justify-content:space-between;align-items:center;background:#0f172a;border-bottom:1px solid #1e293b;padding:12px 16px}
.wallet-pill{background:#16a34a;color:#fff;border:none;border-radius:999px;padding:7px 12px;font-weight:700;cursor:pointer}
.card{background:#1e293b;border-radius:12px;padding:14px;margin-bottom:12px}
.mode-card{display:flex;justify-content:space-between;align-items:center;background:#0f172a;border:1px solid #334155;border-radius:10px;padding:14px;margin-bottom:10px;cursor:pointer}
.tier-row{display:flex;gap:8px;overflow-x:auto;padding:6px 0}
.tier-btn{flex:0 0 auto;background:#0f172a;color:#fff;border:1px solid #475569;border-radius:8px;padding:10px 14px;font-weight:700;cursor:pointer}
.tier-btn.active{background:#22c55e;color:#052e16;border-color:#22c55e}
input,select,button{width:100%;padding:10px;margin:5px 0;border-radius:8px;border:none;font-size:14px}
input,select{background:#0f172a;color:#fff;border:1px solid #334155}
.btn{background:#22c55e;color:#052e16;font-weight:700;cursor:pointer}.btn-blue{background:#3b82f6;color:#fff}.btn-red{background:#ef4444;color:#fff}
.nav{position:fixed;bottom:0;left:0;right:0;display:grid;grid-template-columns:repeat(4,1fr);background:#0f172a;border-top:1px solid #1e293b;padding:6px 0}
.nav button{background:none;color:#94a3b8;margin:0;padding:8px 4px;font-weight:700;cursor:pointer}.nav button.active{color:#22c55e}
.row{border-bottom:1px solid #334155;padding:8px 0;font-size:13px}
.avatar{width:68px;height:68px;border-radius:50%;object-fit:cover;background:#334155}
.avatar-wrap{position:relative;display:inline-block}
.crown{position:absolute;top:-14px;left:50%;transform:translateX(-50%);font-size:24px}
.arena-box{text-align:center;background:#0f172a;border:1px solid #334155;border-radius:12px;padding:16px;margin:8px 0}
.popup{position:fixed;inset:0;background:rgba(2,6,23,.78);display:none;align-items:center;justify-content:center;z-index:50;padding:16px}
.popup-card{background:#1e293b;border:1px solid #475569;border-radius:14px;padding:20px;max-width:340px;width:100%;text-align:center}
.countdown{font-size:44px;font-weight:900;color:#22c55e}
</style></head><body>
<div class="topbar">
  <b>UmpireLudo</b>
  <button id="topWalletBtn" class="wallet-pill" onclick="openTab('wallet')" style="display:none">Wallet: ₹<span id="topBal">0</span></button>
</div>
<div class="wrap">
  <button id="backToMatch" class="btn btn-blue" style="display:none" onclick="returnToMatch()">&#9654; Match mein wapas jao</button>
  <div id="authView">
    <div class="card"><h3>Login</h3><input id="lPhone" placeholder="Mobile Number"><input id="lPass" type="password" placeholder="Password"><button class="btn" onclick="login()">Login</button>
    <button class="btn-blue" onclick="toggleForgot()">Forgot Password?</button></div>
    <div id="forgotBox" class="card" style="display:none"><h3>Forgot Password Request</h3><input id="fPhone" placeholder="Registered Mobile"><input id="fNote" placeholder="Note (optional)"><button class="btn" onclick="sendForgot()">Admin Ko Request Bhejein</button><p id="fMsg" style="font-size:13px;color:#86efac"></p></div>
    <div class="card"><h3>Register</h3><input id="rName" placeholder="Full Name"><input id="rPhone" placeholder="Mobile Number"><input id="rPass" type="password" placeholder="Password"><input id="rRef" placeholder="Referral Code (Optional)"><button class="btn" onclick="register()">Create Account</button></div>
  </div>

  <div id="appView" style="display:none">
    <section id="tab-home">
      <div class="card"><h3>Game Modes</h3>
        <div class="mode-card" onclick="selectMode('classic_4goti')"><div><b>Classic Mode</b><br><small>4 Goti Home — Winner gets 95% pool | Draw = Full Refund</small></div><b>Open &gt;</b></div>
        <div class="mode-card" onclick="selectMode('25_turn')"><div><b>25 Turn Mode</b><br><small>1 step = +1, Home = +56 — Auto Winner / Draw Refund</small></div><b>Open &gt;</b></div>
        <div class="mode-card" onclick="selectMode('5_minute')"><div><b>5 Minute Mode</b><br><small>1 step = +1, Home = +56 — Auto Winner / Draw Refund</small></div><b>Open &gt;</b></div>
      </div>
      <div id="modeDetail" class="card" style="display:none">
        <h3 id="modeTitle"></h3>
        <div id="tierRow" class="tier-row"></div>
        <p id="prizeInfo" style="color:#86efac;font-weight:700"></p>
        <input id="roomCode" placeholder="Ludo Room Code (optional)">
        <button class="btn" onclick="createMatch()">Create Match</button>
        <h4>Matches in this Mode</h4>
        <div id="modeMatches"></div>
      </div>
    </section>

    <section id="tab-matching" style="display:none">
      <div class="card arena-box">
        <h3 id="matchStatusText">Opponent waiting...</h3>
        <p id="matchTimerText" style="color:#94a3b8;font-size:13px"></p>
        <div class="avatar-wrap"><img id="oppAvatar" class="avatar" src=""></div>
        <div id="oppName" style="margin:6px 0 14px;font-weight:700">Waiting...</div>
        <div style="background:#1e293b;padding:10px;border-radius:10px;margin:10px 0">
          <div>Prize Pool</div>
          <b style="font-size:22px;color:#86efac">₹<span id="matchPoolText">0</span></b>
          <div style="font-size:12px;color:#cbd5e1">Winner Share: ₹<span id="matchWinText">0</span></div>
        </div>
        <div class="avatar-wrap"><img id="selfMatchAvatar" class="avatar" src=""></div>
        <div id="selfMatchName" style="margin-top:6px;font-weight:700"></div>
        <button class="btn btn-red" style="margin-top:14px" onclick="leaveMatch()">Cancel Match (Refund)</button>
      </div>
    </section>

    <section id="tab-countdown" style="display:none">
      <div class="card arena-box">
        <h3>Match Starting...</h3>
        <div id="cdNum" class="countdown">3</div>
      </div>
    </section>

    <section id="tab-game" style="display:none">
      <div class="card">
        <div style="display:flex;justify-content:space-between;align-items:center">
          <b>Pool: ₹<span id="gPool">0</span> | Win: ₹<span id="gWin">0</span></b>
          <b id="gModeLabel"></b>
        </div>
        <div style="display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-top:12px;text-align:center">
          <div class="arena-box" style="margin:0">
            <img id="gSelfAvatar" class="avatar" src="">
            <div><b id="gSelfName"></b></div>
            <div style="margin-top:8px;color:#86efac;font-size:18px">My Score: <b id="gMyScore">0</b></div>
            <div style="font-size:12px;color:#94a3b8">Turns: <span id="gMyTurns">0</span> | Home: <span id="gMyHomes">0</span></div>
          </div>
          <div class="arena-box" style="margin:0">
            <img id="gOppAvatar" class="avatar" src="">
            <div><b id="gOppName"></b></div>
            <div id="gOppScoreWrap" style="margin-top:8px;color:#cbd5e1;font-size:14px">Playing...</div>
          </div>
        </div>
        <div id="timerBox" class="arena-box" style="display:none;margin:12px 0 0">
          <div style="font-size:18px">&#9201; Turn Timer: <b id="turnTimer" style="color:#22c55e">15</b>s</div>
          <div style="font-size:13px;color:#94a3b8;margin:4px 0">Skips left: <b id="skipsLeft">3</b>/3</div>
          <div style="font-size:12px;color:#94a3b8">15 second mein move na karne par ek skip lagta hai. Skip khatam hone ke baad agle 15 second mein bhi move nahi kiya to aap auto-leave ho jaoge aur opponent winner.</div>
          <button id="skipBtn" class="btn btn-blue" onclick="skipTurn()">Skip Turn</button>
        </div>
        <div id="scoreControls" style="margin-top:12px">
          <input id="gSteps" type="number" placeholder="Steps moved (+1 each)">
          <input id="gHomes" type="number" min="0" max="4" placeholder="Gotis Home (0-4, +56 each)">
          <input id="gTurns" type="number" min="0" max="25" placeholder="Turns played (for 25-Turn)">
          <button class="btn" onclick="submitScore()">Update Score / Check Result</button>
        </div>
        <button class="btn btn-red" style="margin-top:10px" onclick="leaveMatch()">Leave Match (Opponent winner)</button>
      </div>
    </section>

    <section id="tab-result" style="display:none">
      <div class="card arena-box">
        <h3 id="resHeading">Match Result</h3>
        <div class="avatar-wrap" style="margin-top:14px">
          <span id="resCrown" class="crown">👑</span>
          <img id="resWinnerAvatar" class="avatar" src="">
        </div>
        <div id="resWinnerName" style="font-size:18px;font-weight:700;margin-top:6px"></div>
        <div id="resPrizeText" style="color:#86efac;font-weight:700;margin:8px 0"></div>
        <hr style="border-color:#334155;margin:14px 0">
        <div style="font-size:12px;color:#94a3b8">Opponent</div>
        <img id="resLoserAvatar" class="avatar" src="" style="margin-top:6px">
        <div id="resLoserName" style="font-weight:700;margin-top:4px"></div>
        <button class="btn" style="margin-top:16px" onclick="openTab('home')">Back to Home</button>
      </div>
    </section>

    <section id="tab-wallet" style="display:none">
      <div class="card"><h3>Total Coins: ₹<span id="wBal">0</span></h3><small>Deposit: ₹10–₹10,000 | Withdraw: ₹100–₹5,000</small></div>
      <div class="card"><h3>Deposit (UPI + Admin QR)</h3><p>UPI ID: <b id="upiIdText"></b></p><img id="qrImg" style="max-width:200px;display:none;border-radius:8px;margin-bottom:8px">
        <input id="depAmt" type="number" placeholder="Amount (10 - 10000)"><input id="depUtr" placeholder="UTR / Ref No"><button class="btn" onclick="submitDeposit()">Submit Deposit</button></div>
      <div class="card"><h3>Withdraw</h3><input id="wdAmt" type="number" placeholder="Amount (100 - 5000)"><input id="wdUpi" placeholder="Your UPI ID"><button class="btn btn-blue" onclick="submitWithdraw()">Request Withdraw</button></div>
      <div class="card"><h3>History Filter</h3>
        <select id="histFilter" onchange="renderHistory()">
          <option value="all">All</option><option value="won">Won</option><option value="draw">Draw / Refunded</option>
          <option value="pending">Pending</option><option value="approved">Approved</option><option value="rejected">Rejected</option>
        </select>
      </div>
      <div class="card"><h3>Deposit History</h3><div id="depHist"></div></div>
      <div class="card"><h3>Withdraw History</h3><div id="wdHist"></div></div>
    </section>

    <section id="tab-referral" style="display:none">
      <div class="card"><h3>Referral Program</h3><p>Code: <b id="refCodeText"></b></p><button class="btn btn-blue" onclick="copyRef()">Copy Referral Code</button>
        <p style="margin-top:10px">Jo bhi aapke code se join karega, uske approved deposit par aapko <b>2% commission</b> milega.</p>
        <p>Referred Users: <b id="refCount">0</b> | Total Earned: ₹<b id="refEarn">0</b></p></div>
    </section>

    <section id="tab-profile" style="display:none">
      <div class="card" style="text-align:center">
        <img id="pAvatar" class="avatar" src=""><br><input type="file" accept="image/*" onchange="uploadAvatar(event)" style="max-width:240px;margin:8px auto">
        <input id="pName" placeholder="Username"><button class="btn" onclick="saveProfile()">Save Profile</button>
        <p style="font-size:13px;color:#94a3b8">Mobile: <span id="pPhone"></span></p>
        <button class="btn btn-blue" onclick="openTab('wallet')">Wallet</button>
        <a id="helpLink" target="_blank" style="display:block;padding:10px;background:#0ea5e9;color:#fff;border-radius:8px;text-decoration:none;font-weight:700;margin:6px 0">Help Centre (Telegram)</a>
        <button class="btn btn-red" onclick="logout()">Logout</button>
      </div>
      <div class="card"><h3>History Filter</h3>
        <select id="profFilter" onchange="renderHistory()">
          <option value="all">All</option><option value="won">Won</option><option value="draw">Draw / Refunded</option>
          <option value="pending">Pending</option><option value="approved">Approved</option><option value="rejected">Rejected</option>
        </select>
      </div>
      <div class="card"><h3>Game History</h3><div id="profGameHist"></div></div>
      <div class="card"><h3>Deposit History</h3><div id="profDepHist"></div></div>
      <div class="card"><h3>Withdraw History</h3><div id="profWdHist"></div></div>
    </section>
  </div>
</div>

<div id="waitingPopup" class="popup">
  <div class="popup-card"><h3>Waiting...</h3><p id="waitingPopupText" style="color:#cbd5e1"></p></div>
</div>

<nav id="bottomNav" class="nav" style="display:none">
  <button id="nav-home" class="active" onclick="openTab('home')">Home</button>
  <button id="nav-wallet" onclick="openTab('wallet')">Wallet</button>
  <button id="nav-referral" onclick="openTab('referral')">Referral</button>
  <button id="nav-profile" onclick="openTab('profile')">Profile</button>
</nav>

<script src="/socket.io/socket.io.js"></script>
<script>
const socket = io();
const TIERS=[10,20,50,100,200,300,500,1000,5000];
const MODE_NAMES={classic_4goti:'Classic Mode (4-Goti)','25_turn':'25 Turn Mode','5_minute':'5 Minute Mode'};
const FALLBACK_AVATAR='data:image/svg+xml;utf8,<svg xmlns="http://www.w3.org/2000/svg" width="80" height="80"><rect width="80" height="80" fill="%23334155"/><circle cx="40" cy="30" r="14" fill="%2394a3b8"/><ellipse cx="40" cy="66" rx="24" ry="16" fill="%2394a3b8"/></svg>';
let user=JSON.parse(localStorage.getItem('ul_user')||'null'),settings={},currentMode='classic_4goti',selectedTier=10;
let activeMatchId=null,countdownTimer=null,countdownDoneForMatch=null,waitTimer=null,historyCache={deposits:[],withdrawals:[],games:[]};
const MAX_SKIPS=3;
let timeOffset=0,myDeadline=0,turnTick=null,currentMatch=null;
const api=(u,o={})=>fetch(u,{headers:{'Content-Type':'application/json'},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});
const fmtDate=iso=>iso?new Date(iso).toLocaleString('en-IN',{dateStyle:'medium',timeStyle:'short'}):'';
function toggleForgot(){forgotBox.style.display=forgotBox.style.display==='none'?'block':'none';}
async function sendForgot(){try{const d=await api('/api/forgot-password',{method:'POST',body:JSON.stringify({phone:fPhone.value,note:fNote.value})});fMsg.innerHTML='Request sent! Help ke liye <a href="'+d.telegramUrl+'" target="_blank" style="color:#fff">Telegram</a> join karein.';}catch(e){alert(e.message);}}
async function login(){try{user=(await api('/api/login',{method:'POST',body:JSON.stringify({phone:lPhone.value,password:lPass.value})})).user;localStorage.setItem('ul_user',JSON.stringify(user));boot();}catch(e){alert(e.message);}}
async function register(){try{user=(await api('/api/register',{method:'POST',body:JSON.stringify({name:rName.value,phone:rPhone.value,password:rPass.value,referralCode:rRef.value})})).user;localStorage.setItem('ul_user',JSON.stringify(user));boot();}catch(e){alert(e.message);}}
function logout(){user=null;activeMatchId=null;localStorage.removeItem('ul_user');boot();}
function openTab(t){
  ['home','matching','countdown','game','result','wallet','referral','profile'].forEach(k=>{
    const el=document.getElementById('tab-'+k);if(el)el.style.display=k===t?'block':'none';
  });
  ['home','wallet','referral','profile'].forEach(k=>{
    const nav=document.getElementById('nav-'+k);if(nav)nav.classList.toggle('active',k===t);
  });
  if(t!=='game')stopTurnTimer();
  const live=activeMatchId&&currentMatch&&currentMatch.id===activeMatchId&&currentMatch.status==='active';
  backToMatch.style.display=(live&&t!=='game'&&t!=='countdown')?'block':'none';
  if(t==='wallet'||t==='profile')loadHistory();
  if(t==='home'){loadModeMatches();refreshUser();}
}
function returnToMatch(){if(currentMatch){renderGameArena(currentMatch);openTab('game');}}
function startTurnTimer(){
  clearInterval(turnTick);
  const tick=()=>{
    if(!myDeadline){turnTimer.textContent='--';return;}
    const left=Math.max(0,Math.ceil((myDeadline-(Date.now()+timeOffset))/1000));
    turnTimer.textContent=left;
    turnTimer.style.color=left<=5?'#ef4444':'#22c55e';
  };
  tick();turnTick=setInterval(tick,300);
}
function stopTurnTimer(){clearInterval(turnTick);}
function skipTurn(){
  if(!activeMatchId)return;
  socket.emit('match:skip',{matchId:activeMatchId,userId:user.id},(res)=>{
    if(res&&res.error)alert(res.error);
  });
}
async function leaveMatch(){
  if(!activeMatchId)return;
  const isActive=currentMatch&&currentMatch.status==='active';
  const msg=isActive?'Leave karne par opponent winner ho jayega aur aapki entry fee chali jayegi. Pakka leave karna hai?':'Match cancel karke entry fee refund lena hai?';
  if(!confirm(msg))return;
  try{
    const d=await api('/api/matches/'+activeMatchId+'/leave',{method:'POST',body:JSON.stringify({userId:user.id})});
    handleMatchUpdate(d.match);
  }catch(e){alert(e.message);}
}
async function resumeActiveMatch(){
  try{
    const h=await api('/api/user/'+user.id+'/history');
    const g=(h.games||[]).find(x=>x.status==='active');
    if(!g)return;
    const d=await api('/api/matches/'+g.id);
    countdownDoneForMatch=g.id;joinMatchRoom(g.id);
    handleMatchUpdate(d.match);openTab('game');
  }catch(e){}
}
function renderTiers(){const pct=settings.winnerPercent||95;tierRow.innerHTML=TIERS.map(t=>'<button class="tier-btn '+(t===selectedTier?'active':'')+'" onclick="pickTier('+t+')">₹'+t+'</button>').join('');const pool=selectedTier*2;prizeInfo.textContent='Entry ₹'+selectedTier+' | Pool ₹'+pool+' | Winner Prize ('+pct+'%): ₹'+Math.floor(pool*pct/100);}
function pickTier(t){selectedTier=t;renderTiers();}
function selectMode(m){currentMode=m;modeDetail.style.display='block';modeTitle.textContent=MODE_NAMES[m];renderTiers();loadModeMatches();}
function showWaitingPopup(msg){waitingPopupText.textContent=msg;waitingPopup.style.display='flex';}
function hideWaitingPopup(){waitingPopup.style.display='none';}
function joinMatchRoom(id){activeMatchId=id;socket.emit('match:join_room',id);}
async function createMatch(){
  showWaitingPopup('₹'+selectedTier+' match create ho raha hai...');
  try{
    const d=await api('/api/matches',{method:'POST',body:JSON.stringify({userId:user.id,mode:currentMode,entryFee:selectedTier,roomCode:roomCode.value})});
    countdownDoneForMatch=null;joinMatchRoom(d.match.id);await refreshUser();hideWaitingPopup();openTab('matching');handleMatchUpdate(d.match);
  }catch(e){hideWaitingPopup();alert(e.message);}
}
async function joinMatch(id,fee){
  showWaitingPopup('₹'+fee+' match join ho raha hai, waiting...');
  try{
    const d=await api('/api/matches/'+id+'/join',{method:'POST',body:JSON.stringify({userId:user.id})});
    countdownDoneForMatch=null;joinMatchRoom(d.match.id);await refreshUser();hideWaitingPopup();handleMatchUpdate(d.match);
  }catch(e){hideWaitingPopup();alert(e.message);}
}
async function loadModeMatches(){
  const ms=await api('/api/matches?mode='+currentMode);
  modeMatches.innerHTML=ms.map(m=>'<div class="row">₹'+m.entryFee+' | Pool ₹'+m.pool+' | Win ₹'+m.winnerPrize+' ('+m.status+')<br>'+m.creatorName+(m.joinerName?' vs '+m.joinerName:'')+(m.status==='open'&&m.creatorId!==user.id?'<button class="btn" onclick="joinMatch(\\''+m.id+'\\','+m.entryFee+')">Join</button>':'')+'</div>').join('')||'<small>No matches yet</small>';
}
function startWaitTimer(m){
  clearInterval(waitTimer);
  const tick=()=>{
    const left=Math.max(0,60-Math.floor((Date.now()-new Date(m.createdAt).getTime())/1000));
    matchTimerText.textContent='Auto-cancel in '+left+'s';
    if(left<=0)clearInterval(waitTimer);
  };
  tick();waitTimer=setInterval(tick,1000);
}
function runCountdown(seconds,done){
  clearInterval(countdownTimer);openTab('countdown');
  let n=seconds||3;cdNum.textContent=n;
  countdownTimer=setInterval(()=>{n-=1;if(n<=0){clearInterval(countdownTimer);done();}else cdNum.textContent=n;},1000);
}
function handleMatchUpdate(m){
  if(!user||!m)return;
  if(m.serverNow)timeOffset=m.serverNow-Date.now();
  if(m.mode===currentMode&&document.getElementById('tab-home').style.display==='block')loadModeMatches();
  if(m.id!==activeMatchId)return;
  currentMatch=m;
  if(m.status==='expired_refunded'){
    clearInterval(waitTimer);activeMatchId=null;currentMatch=null;refreshUser();
    alert('1 minute mein opponent nahi mila. Entry fee refund ho gayi.');openTab('home');return;
  }
  if(m.status==='cancelled_refunded'){
    clearInterval(waitTimer);activeMatchId=null;currentMatch=null;refreshUser();
    alert('Match cancel ho gaya. Entry fee refund ho gayi.');openTab('home');return;
  }
  if(m.status==='open'){
    openTab('matching');matchStatusText.textContent='Opponent waiting...';startWaitTimer(m);
    matchPoolText.textContent=m.pool;matchWinText.textContent=m.winnerPrize;
    oppAvatar.src=FALLBACK_AVATAR;oppName.textContent='Waiting...';
    selfMatchAvatar.src=user.avatar||FALLBACK_AVATAR;selfMatchName.textContent=user.name;return;
  }
  clearInterval(waitTimer);
  if(m.status==='active'){
    const isCreator=m.creatorId===user.id;
    oppAvatar.src=(isCreator?m.joinerAvatar:m.creatorAvatar)||FALLBACK_AVATAR;
    oppName.textContent=(isCreator?m.joinerName:m.creatorName)||'Opponent';
    selfMatchAvatar.src=user.avatar||FALLBACK_AVATAR;selfMatchName.textContent=user.name;
    matchPoolText.textContent=m.pool;matchWinText.textContent=m.winnerPrize;
    if(countdownDoneForMatch!==m.id){
      countdownDoneForMatch=m.id;
      runCountdown(3,()=>{renderGameArena(m);openTab('game');});
    }else renderGameArena(m);
    return;
  }
  if(m.status==='completed'||m.status==='refunded_draw'){
    activeMatchId=null;currentMatch=null;stopTurnTimer();refreshUser();renderResultScreen(m);openTab('result');
  }
}
socket.on('match:update',handleMatchUpdate);
socket.on('match:countdown',({matchId,seconds})=>{
  if(matchId===activeMatchId&&countdownDoneForMatch!==matchId){
    countdownDoneForMatch=matchId;
    runCountdown(seconds||3,()=>{});
  }
});
function renderGameArena(m){
  const isCreator=m.creatorId===user.id;
  const myScore=(m.scores&&m.scores[user.id])||{stepsMoved:0,gotisHome:0,turnsPlayed:0,totalScore:0};
  gPool.textContent=m.pool;gWin.textContent=m.winnerPrize;gModeLabel.textContent=MODE_NAMES[m.mode]||m.mode;
  gSelfAvatar.src=user.avatar||FALLBACK_AVATAR;gSelfName.textContent=user.name;
  gOppAvatar.src=(isCreator?m.joinerAvatar:m.creatorAvatar)||FALLBACK_AVATAR;
  gOppName.textContent=(isCreator?m.joinerName:m.creatorName)||'Opponent';
  gMyScore.textContent=myScore.totalScore;gMyTurns.textContent=myScore.turnsPlayed;gMyHomes.textContent=myScore.gotisHome;
  gOppScoreWrap.textContent=(m.mode==='25_turn'||m.mode==='5_minute')?'Opponent score hidden (side view)':'Classic 4-Goti Race';
  const timed=(m.mode==='25_turn'||m.mode==='5_minute');
  timerBox.style.display=timed?'block':'none';
  if(timed){
    const used=(m.skips&&m.skips[user.id])||0;
    skipsLeft.textContent=Math.max(0,MAX_SKIPS-used);
    skipBtn.disabled=used>=MAX_SKIPS;
    const done=m.mode==='25_turn'&&myScore.turnsPlayed>=25;
    myDeadline=done?0:((m.turnDeadlines&&m.turnDeadlines[user.id])||0);
    startTurnTimer();
  }else{myDeadline=0;stopTurnTimer();}
}
function submitScore(){
  if(!activeMatchId)return;
  socket.emit('match:score',{
    matchId:activeMatchId,userId:user.id,
    stepsMoved:gSteps.value===''?undefined:Number(gSteps.value),
    gotisHome:gHomes.value===''?undefined:Number(gHomes.value),
    turnsPlayed:gTurns.value===''?undefined:Number(gTurns.value)
  },(res)=>{
    if(res&&res.error)return alert(res.error);
    if(res&&res.match&&res.match.status==='active')alert('Score updated');
  });
}
function renderResultScreen(m){
  if(m.status==='refunded_draw'){
    resHeading.textContent='Match Draw — Full Refund';resCrown.style.display='none';
    resWinnerAvatar.src=m.creatorAvatar||FALLBACK_AVATAR;resWinnerName.textContent=m.creatorName;
    resLoserAvatar.src=m.joinerAvatar||FALLBACK_AVATAR;resLoserName.textContent=m.joinerName;
    resPrizeText.textContent='Dono players ko ₹'+m.entryFee+' refund kiya gaya.';return;
  }
  const winCreator=m.winnerId===m.creatorId;
  resCrown.style.display='block';resHeading.textContent='Match Result';
  resWinnerAvatar.src=(winCreator?m.creatorAvatar:m.joinerAvatar)||FALLBACK_AVATAR;
  resWinnerName.textContent=winCreator?m.creatorName:m.joinerName;
  resLoserAvatar.src=(winCreator?m.joinerAvatar:m.creatorAvatar)||FALLBACK_AVATAR;
  resLoserName.textContent=winCreator?m.joinerName:m.creatorName;
  resPrizeText.textContent='Pool ₹'+m.pool+' | Winner Prize: ₹'+(m.winnerPrize||0);
  if(m.leftBy){
    const iLeft=m.leftBy===user.id;
    if(m.leaveReason==='skips')resHeading.textContent=iLeft?'Skips khatam - aap auto-leave hue, opponent jeeta':'Opponent auto-leave ho gaya (skips khatam) - aap jeete!';
    else resHeading.textContent=iLeft?'Aapne match leave kiya - opponent jeeta':'Opponent ne match chhod diya - aap jeete!';
  }
}
async function submitDeposit(){try{await api('/api/deposits',{method:'POST',body:JSON.stringify({userId:user.id,amount:depAmt.value,utr:depUtr.value})});alert('Deposit request sent');depAmt.value='';depUtr.value='';loadHistory();}catch(e){alert(e.message);}}
async function submitWithdraw(){try{await api('/api/withdrawals',{method:'POST',body:JSON.stringify({userId:user.id,amount:wdAmt.value,upiId:wdUpi.value})});alert('Withdrawal request sent');wdAmt.value='';wdUpi.value='';await refreshUser();loadHistory();}catch(e){alert(e.message);}}
async function loadHistory(){
  upiIdText.textContent=settings.upiId||'';
  if(settings.qrImage){qrImg.src=settings.qrImage;qrImg.style.display='block';}else{qrImg.style.display='none';}
  historyCache=await api('/api/user/'+user.id+'/history');renderHistory();
}
function renderHistory(){
  const activeFilter=(document.getElementById('tab-profile').style.display==='block'?profFilter.value:histFilter.value)||'all';
  const deps=historyCache.deposits.filter(d=>activeFilter==='all'||d.status===activeFilter);
  const wds=historyCache.withdrawals.filter(w=>activeFilter==='all'||w.status===activeFilter);
  const games=historyCache.games.filter(g=>{
    if(activeFilter==='all')return true;
    if(activeFilter==='won')return g.winnerId===user.id;
    if(activeFilter==='draw')return g.status==='refunded_draw';
    return g.status===activeFilter;
  });
  const depHtml=deps.map(d=>'<div class="row">+₹'+d.amount+' | UTR: '+d.utr+' | <b>'+d.status+'</b><br><small style="color:#94a3b8">'+fmtDate(d.createdAt)+'</small></div>').join('')||'<small>No deposits</small>';
  const wdHtml=wds.map(w=>'<div class="row">-₹'+w.amount+' | '+w.upiId+' | <b>'+w.status+'</b><br><small style="color:#94a3b8">'+fmtDate(w.createdAt)+'</small></div>').join('')||'<small>No withdrawals</small>';
  const gameHtml=games.map(g=>{
    const result=g.status==='refunded_draw'?'Draw (Refunded)':(g.winnerId===user.id?'Won ₹'+(g.winnerPrize||0):g.status);
    return '<div class="row"><b>'+(MODE_NAMES[g.mode]||g.mode)+'</b> | Entry ₹'+g.entryFee+' | '+g.creatorName+(g.joinerName?' vs '+g.joinerName:'')+' | <b>'+result+'</b><br><small style="color:#94a3b8">'+fmtDate(g.createdAt)+'</small></div>';
  }).join('')||'<small>No games yet</small>';
  depHist.innerHTML=depHtml;wdHist.innerHTML=wdHtml;profDepHist.innerHTML=depHtml;profWdHist.innerHTML=wdHtml;profGameHist.innerHTML=gameHtml;
}
function copyRef(){navigator.clipboard?.writeText(refCodeText.textContent);alert('Copied');}
function uploadAvatar(e){const f=e.target.files[0];if(!f)return;const r=new FileReader();r.onload=()=>{user.avatar=r.result;pAvatar.src=r.result;};r.readAsDataURL(f);}
async function saveProfile(){const res=await api('/api/user/'+user.id+'/profile',{method:'POST',body:JSON.stringify({name:pName.value,avatar:user.avatar})});user={...user,...res.user};localStorage.setItem('ul_user',JSON.stringify(user));alert('Saved');refreshUser();}
async function refreshUser(){const u=await api('/api/user/'+user.id);user={...user,...u};localStorage.setItem('ul_user',JSON.stringify(user));topBal.textContent=user.balance;wBal.textContent=user.balance;refCodeText.textContent=user.referralCode;refCount.textContent=user.referralsCount||0;refEarn.textContent=user.referralEarnings||0;pName.value=user.name;pPhone.textContent=user.phone;pAvatar.src=user.avatar||FALLBACK_AVATAR;}
async function boot(){settings=await api('/api/settings');helpLink.href=settings.telegramUrl||'https://t.me';authView.style.display=user?'none':'block';appView.style.display=user?'block':'none';bottomNav.style.display=user?'grid':'none';topWalletBtn.style.display=user?'inline-block':'none';if(!user)return;await refreshUser();selectMode(currentMode);loadHistory();resumeActiveMatch();}
boot();
</script></body></html>`);
});

// ---------- ADMIN PANEL ----------
app.get('/admin', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Admin</title>
<style>body{font-family:system-ui,sans-serif;background:#0b1120;color:#f1f5f9;max-width:980px;margin:auto;padding:16px}.card{background:#1e293b;padding:14px;border-radius:10px;margin-bottom:12px}input,button{padding:8px 10px;border-radius:6px;border:none;margin:3px}button{background:#22c55e;color:#052e16;font-weight:700;cursor:pointer}.red{background:#ef4444;color:#fff}.row{border-bottom:1px solid #334155;padding:8px 0;font-size:13px}</style></head><body>
<h2>UmpireLudo Admin Panel</h2>
<div id="loginBox" class="card"><input id="admUser" placeholder="Username"><input id="admPass" type="password" placeholder="Password"><button onclick="adminLogin()">Login</button></div>
<div id="panelBox" style="display:none">
  <button onclick="loadData()">Refresh</button><button class="red" onclick="logout()">Logout</button>
  <div class="card"><h3>QR & Settings (Winner % fixed default 95, Referral 2%)</h3>
    UPI: <input id="sUpi"><br>Telegram: <input id="sTg" style="width:260px"><br>Winner %: <input id="sWin" type="number" style="width:70px"><br>
    QR URL: <input id="sQrUrl" style="width:280px" placeholder="https://... or upload below"><input type="file" accept="image/*" onchange="onQrFile(event)"><br>
    <img id="qrPreview" style="max-width:160px;display:none;margin-top:6px"><br><button onclick="saveSettings()">Save QR & Settings</button></div>
  <div class="card"><h3>Pending Deposits</h3><div id="depList"></div></div>
  <div class="card"><h3>Pending Withdrawals</h3><div id="wdList"></div></div>
  <div class="card"><h3>Password Reset Requests</h3><div id="pwdList"></div></div>
  <div class="card"><h3>Active Matches</h3><div id="matchList"></div></div>
  <div class="card"><h3>Users & Passwords</h3><div id="userList"></div></div>
</div>
<script>
let token=localStorage.getItem('ul_adm')||'',qrData='';
const aApi=(u,o={})=>fetch(u,{headers:{'Content-Type':'application/json','x-admin-token':token},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});
async function adminLogin(){try{token=(await aApi('/api/admin/login',{method:'POST',body:JSON.stringify({username:admUser.value,password:admPass.value})})).token;localStorage.setItem('ul_adm',token);show();}catch(e){alert(e.message);}}
function logout(){token='';localStorage.removeItem('ul_adm');loginBox.style.display='block';panelBox.style.display='none';}
function show(){loginBox.style.display='none';panelBox.style.display='block';loadData();}
function onQrFile(e){const f=e.target.files[0];if(!f)return;const r=new FileReader();r.onload=()=>{qrData=r.result;qrPreview.src=qrData;qrPreview.style.display='block';};r.readAsDataURL(f);}
async function loadData(){try{const db=await aApi('/api/admin/data');
  sUpi.value=db.settings.upiId||'';sTg.value=db.settings.telegramUrl||'';sWin.value=db.settings.winnerPercent||95;qrData=db.settings.qrImage||'';if(qrData){qrPreview.src=qrData;qrPreview.style.display='block';}
  depList.innerHTML=db.deposits.filter(d=>d.status==='pending').map(d=>'<div class="row">'+d.name+' ('+d.phone+') ₹'+d.amount+' UTR:'+d.utr+' <button onclick="act(\\'deposits\\',\\''+d.id+'\\',\\'approve\\')">Approve</button><button class="red" onclick="act(\\'deposits\\',\\''+d.id+'\\',\\'reject\\')">Reject</button></div>').join('')||'<small>None</small>';
  wdList.innerHTML=db.withdrawals.filter(w=>w.status==='pending').map(w=>'<div class="row">'+w.name+' ('+w.phone+') ₹'+w.amount+' UPI:'+w.upiId+' <button onclick="act(\\'withdrawals\\',\\''+w.id+'\\',\\'approve\\')">Approve</button><button class="red" onclick="act(\\'withdrawals\\',\\''+w.id+'\\',\\'reject\\')">Reject</button></div>').join('')||'<small>None</small>';
  pwdList.innerHTML=db.passwordRequests.filter(p=>p.status==='pending').map(p=>'<div class="row">'+p.phone+' ('+(p.note||'')+') <input id="np_'+p.id+'" placeholder="New password"><button onclick="resolvePwd(\\''+p.id+'\\')">Set & Resolve</button></div>').join('')||'<small>None</small>';
  matchList.innerHTML=db.matches.filter(m=>m.status==='active').map(m=>'<div class="row"><b>'+m.mode+'</b> ₹'+m.entryFee+' '+m.creatorName+' vs '+m.joinerName+' <button onclick="resMatch(\\''+m.id+'\\',\\''+m.creatorId+'\\')">'+m.creatorName+'</button><button onclick="resMatch(\\''+m.id+'\\',\\''+m.joinerId+'\\')">'+m.joinerName+'</button></div>').join('')||'<small>None</small>';
  userList.innerHTML=db.users.map(u=>'<div class="row"><b>'+u.name+'</b> | '+u.phone+' | Pass: <code>'+u.password+'</code> | Bal: ₹'+u.balance+' <button onclick="adjWallet(\\''+u.id+'\\',100)">+100</button><button class="red" onclick="toggleBlock(\\''+u.id+'\\','+(!u.blocked)+')">'+(u.blocked?'Unblock':'Block')+'</button></div>').join('')||'<small>No users</small>';
}catch(e){logout();}}
async function saveSettings(){const qr=sQrUrl.value.trim()||qrData;const d=await aApi('/api/admin/settings',{method:'POST',body:JSON.stringify({upiId:sUpi.value.trim(),telegramUrl:sTg.value.trim(),winnerPercent:Number(sWin.value),qrImage:qr})});qrData=d.settings.qrImage||'';sQrUrl.value='';alert('Saved');loadData();}
async function act(type,id,action){await aApi('/api/admin/'+type+'/'+id,{method:'POST',body:JSON.stringify({action})});loadData();}
async function resolvePwd(id){await aApi('/api/admin/password-requests/'+id+'/resolve',{method:'POST',body:JSON.stringify({newPassword:document.getElementById('np_'+id).value})});loadData();}
async function resMatch(id,winnerId){const r=await aApi('/api/admin/matches/'+id+'/resolve',{method:'POST',body:JSON.stringify({winnerId})});alert('Prize ₹'+r.prize);loadData();}
async function adjWallet(id,delta){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({delta})});loadData();}
async function toggleBlock(id,blocked){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({blocked})});loadData();}
if(token)show();
</script></body></html>`);
});

server.listen(PORT, () => console.log(`App: http://localhost:${PORT} | Admin: http://localhost:${PORT}/admin`));
