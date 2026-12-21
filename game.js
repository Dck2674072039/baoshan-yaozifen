/* ============================================================
   《保山幺子分》—— 云南保山四人两对家百分扑克（单机 vs 3 AI）
   纯原生 JS + DOM + WebAudio，无外部依赖、无外部素材
   规则：52 张无王；A 最大；A/10=10 分、5=5 分共 100 分；
        每人 12 张 + 4 底牌；70 起叫每档 +5 最高 100（叫 100 须亮主牌 A）；
        庄家定主 → 收底牌 → 埋 4 张（A/10/5 不可埋，埋主牌亮明）；
        跟花出牌、主牌可杀、大者收分领出；庄家方吃到 ≥ 叫分即胜，
        闲家 0 分“光头”庄家方 ±4；每副底注 1 分，共 8 副比总分。
   座位（逆时针 0→1→2→3）：0 你(南/下) · 1 小幺(东/右) · 2 阿保(北/上/对家) · 3 阿分(西/左)
   ============================================================ */
(() => {
  'use strict';

  /* =========================================================
     1. 常量与配置
     ========================================================= */
  const SUITS = [
    { key: 'S', sym: '♠', name: '黑桃', red: false },
    { key: 'H', sym: '♥', name: '红桃', red: true },
    { key: 'C', sym: '♣', name: '梅花', red: false },
    { key: 'D', sym: '♦', name: '方块', red: true },
  ];
  const RANK_NAME = { 14: 'A', 13: 'K', 12: 'Q', 11: 'J', 10: '10' };
  const NAMES = ['你', '小幺', '阿保', '阿分'];
  const SHORT = ['你', '小幺', '阿保', '阿分'];
  const CFG = {
    matchDeals: 8,
    startBid: 70,
    bidStep: 5,
    maxBid: 100,
    startCoins: 10,        // 每位玩家初始金币
    baseStake: 1,          // 每副基础底注：每人 1 金币（赢家两人各得、输家两人各付）
    guangtouStake: 4,      // 光头：底注按 4 倍（每人 4 金币）
    huaboMult: 3,          // 划拨：庄家未定主前闲家喊，底注翻两倍 → ×3
    daoboMult: 2,          // 倒拨：庄家定主后闲家喊，底注翻一倍 → ×2（与划拨二选一）
    autoDoubleOver: 85,    // 叫分大于 85（90/95/100）：自动翻两倍（×3），等同自动划拨
    autoDoubleMult: 3,
    guangtouExtra: 10,     // 光头：闲家每人额外多出 10 金币（庄家方每人多拿 10，不乘倍数）
    aiHuaboTh: 28,         // AI 闲家喊划拨的防守牌力阈值（经 1000 副模拟：约 15% 叫出，胜率≈76%）
    aiDaoboTh: 30,         // AI 闲家喊倒拨的防守牌力阈值（约 21% 叫出，胜率≈70%）
    aiDelay: 780,
    storage: { best: 'dz_bf_best_v1', muted: 'dz_bf_muted_v1' },
  };
  const partnerOf = (seat) => (seat + 2) % 4;
  const teamOf = (seat) => (seat % 2 === 0 ? 'me' : 'opp'); // 0,2 我方；1,3 对方
  const nextSeat = (seat) => (seat + 1) % 4;

  /* =========================================================
     2. 工具与牌面基础
     ========================================================= */
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  function mulberry32(seed) {
    let a = seed >>> 0;
    return () => {
      a |= 0; a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  function shuffle(arr, rng) {
    const r = rng || Math.random;
    for (let i = arr.length - 1; i > 0; i--) {
      const j = Math.floor(r() * (i + 1));
      const t = arr[i]; arr[i] = arr[j]; arr[j] = t;
    }
    return arr;
  }
  const rankName = (r) => RANK_NAME[r] || String(r);
  const cardLabel = (c) => SUITS[c.s].sym + rankName(c.r);
  const cardPoints = (c) => (c.r === 14 || c.r === 10 ? 10 : c.r === 5 ? 5 : 0);
  const mkCard = (s, r) => ({ s, r, id: SUITS[s].key + r });

  function makeDeck() {
    const deck = [];
    for (let s = 0; s < 4; s++) for (let r = 2; r <= 14; r++) deck.push(mkCard(s, r));
    return deck;
  }

  // 手牌排序：主牌优先（若已定主），其余固定花色顺序 S H C D，牌点从大到小
  function sortHand(cards, trump) {
    const suitOrder = (s) => (trump != null && s === trump ? -1 : s);
    cards.sort((a, b) => {
      const oa = suitOrder(a.s), ob = suitOrder(b.s);
      if (oa !== ob) return oa - ob;
      return b.r - a.r;
    });
    return cards;
  }

  /* =========================================================
     3. 纯规则函数（可单测）
     ========================================================= */
  // 牌 c 能否压过当前最大牌 b（领出花色 led，主牌 trump）
  function beatsCard(c, b, led, trump) {
    if (c.s === b.s) return c.r > b.r;
    return c.s === trump && b.s !== trump;
  }
  // 返回本轮最大牌的座位
  function trickWinner(trick, trump) {
    let best = trick[0];
    const led = trick[0].card.s;
    for (let i = 1; i < trick.length; i++) {
      if (beatsCard(trick[i].card, best.card, led, trump)) best = trick[i];
    }
    return best.seat;
  }
  // 合法出牌：有领出花色必须跟出；否则任意牌
  function legalPlays(hand, trick) {
    if (!trick || !trick.length) return hand.slice();
    const led = trick[0].card.s;
    const follow = hand.filter((c) => c.s === led);
    return follow.length ? follow : hand.slice();
  }
  const BURY_FORBIDDEN = (c) => cardPoints(c) > 0; // A、10、5 不可埋底

  /* =========================================================
     4. AI 策略（叫分 / 定主 / 埋底 / 出牌）
     ========================================================= */
  // 评估某花色做主牌的牌力
  function evalTrumpSuit(hand, suit) {
    const trumps = hand.filter((c) => c.s === suit);
    let sc = trumps.length * 1.15;
    for (const c of trumps) sc += c.r === 14 ? 4.2 : c.r === 13 ? 2.8 : c.r === 12 ? 1.6 : c.r === 11 ? 0.9 : 0;
    for (const c of hand) {
      if (c.s === suit) continue;
      sc += c.r === 14 ? 2.1 : c.r === 13 ? 1.2 : c.r === 12 ? 0.5 : 0;
    }
    for (let s = 0; s < 4; s++) {
      if (s === suit) continue;
      const len = hand.filter((c) => c.s === s).length;
      if (len === 0) sc += 1.4;
      else if (len === 1) sc += 0.7;
    }
    return sc;
  }
  function bestTrumpEval(hand, mustHoldAceSuit) {
    let bestSuit = 0, bestScore = -1e9;
    for (let s = 0; s < 4; s++) {
      if (mustHoldAceSuit && !hand.some((c) => c.s === s && c.r === 14)) continue;
      const sc = evalTrumpSuit(hand, s);
      if (sc > bestScore) { bestScore = sc; bestSuit = s; }
    }
    return { suit: bestSuit, score: bestScore };
  }
  function aiChooseTrumpSuit(hand, bidHigh) {
    return bestTrumpEval(hand, bidHigh >= CFG.maxBid).suit;
  }
  // AI 叫分：返回想叫的分数（5 的倍数），不够跟叫则返回 0（不叫）
  // 阈值来自 500 副×4 家模拟：按 bestTrumpEval 分数分桶，取各桶实际得分的 ~55 分位，
  // 牌力不够直接不叫（避免四家都抢 70），够强才逐级加叫。
  function bidFromScore(sc) {
    if (sc < 11.5) return 0;
    if (sc < 15.0) return 70;
    if (sc < 16.8) return 75;
    if (sc < 18.5) return 80;
    if (sc < 20.0) return 85;
    // 叫分 > 85 会自动翻两倍（×3），风险更大，因此 90+ 档位阈值调高
    if (sc < 22.2) return 90;
    if (sc < 24.5) return 95;
    return 100;
  }
  function aiBidAmount(hand, nextAmount) {
    const best = bestTrumpEval(hand, false);
    const hasA = hand.some((c) => c.s === best.suit && c.r === 14);
    let want = bidFromScore(best.score);
    if (want >= CFG.maxBid && !hasA) want = 95; // 叫 100 须亮主牌 A
    if (want < nextAmount) return 0;
    return Math.min(CFG.maxBid, want);
  }
  // AI 埋底：非分牌中优先埋短门小牌，尽量不埋主牌
  function aiBuryCards(hand, trump) {
    const cands = hand.filter((c) => !BURY_FORBIDDEN(c));
    const suitLen = {};
    cands.forEach((c) => { suitLen[c.s] = (suitLen[c.s] || 0) + 1; });
    cands.sort((a, b) => {
      const ta = a.s === trump ? 1 : 0, tb = b.s === trump ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (suitLen[a.s] !== suitLen[b.s]) return suitLen[a.s] - suitLen[b.s];
      return a.r - b.r;
    });
    return cands.slice(0, 4);
  }
  // 防守牌力评估（闲家判断是否划拨/倒拨用）：分数牌 + 大牌 + 主牌/缺门
  function defenseScore(hand, trump) {
    let sc = 0;
    for (const c of hand) {
      sc += cardPoints(c) * 0.55;
      sc += c.r === 14 ? 3.2 : c.r === 13 ? 2.2 : c.r === 12 ? 1.1 : c.r === 11 ? 0.5 : 0;
      if (trump != null && c.s === trump) sc += 1.1 + (c.r === 14 ? 2.2 : c.r === 13 ? 1.4 : 0);
    }
    if (trump != null) {
      for (let s = 0; s < 4; s++) {
        if (s === trump) continue;
        const len = hand.filter((c) => c.s === s).length;
        if (len === 0) sc += 1.2; else if (len === 1) sc += 0.5;
      }
    }
    return sc;
  }
  // AI 闲家（座位 1 小幺 / 3 阿分）是否喊加倍；返回 { seat, yes } 或 null
  function aiDecideDouble(kind, trump) {
    let best = { seat: -1, sc: -1 };
    for (const seat of [1, 3]) {
      const sc = defenseScore(S.hands[seat], kind === 'daobo' ? trump : null);
      if (sc > best.sc) best = { seat, sc };
    }
    if (best.seat < 0) return null;
    const th = kind === 'daobo' ? CFG.aiDaoboTh : CFG.aiHuaboTh;
    return { seat: best.seat, yes: best.sc >= th, score: best.sc };
  }

  // AI 出牌（合作意识：对家领先时喂分；对手领先时便宜吃进/垫小牌）
  function aiChooseCard(hand, trick, seat, ctx) {
    const trump = ctx.trump, declarer = ctx.declarer;
    const partner = partnerOf(seat);
    const legal = legalPlays(hand, trick);
    if (!legal.length) return null;
    const myDec = seat % 2 === declarer % 2;
    const isTrump = (c) => c.s === trump;
    const pts = cardPoints;
    const byRankAsc = (a, b) => a.r - b.r;

    // ---------- 领出 ----------
    if (!trick.length) {
      const trumps = legal.filter(isTrump).sort((a, b) => b.r - a.r);
      const sideAces = legal.filter((c) => !isTrump(c) && c.r === 14);
      if (myDec) {
        if (trumps.length && trumps[0].r >= 13) return trumps[0];       // 庄家方：先拔主 A/K
        if (sideAces.length) return sideAces[0];
      } else if (sideAces.length) {
        return sideAces[0];                                               // 闲家：有副牌 A 先兑现
      }
      // 出最长非主花色的最小非分牌
      const sideSuits = [0, 1, 2, 3].filter((s) => s !== trump);
      let bestSuit = -1, bestLen = -1;
      for (const s of sideSuits) {
        const len = hand.filter((c) => c.s === s).length;
        if (len > bestLen) { bestLen = len; bestSuit = s; }
      }
      const pool = legal.filter((c) => c.s === bestSuit);
      const nonPts = pool.filter((c) => pts(c) === 0).sort(byRankAsc);
      if (nonPts.length) return nonPts[0];
      const anyNon = legal.filter((c) => pts(c) === 0 && !isTrump(c)).sort(byRankAsc);
      if (anyNon.length) return anyNon[0];
      return (pool.length ? pool : legal).slice().sort(byRankAsc)[0];
    }

    // ---------- 跟牌 / 垫牌 ----------
    const led = trick[0].card.s;
    const curWinnerSeat = trickWinner(trick, trump);
    const curWinnerCard = trick.find((x) => x.seat === curWinnerSeat).card;
    const partnerWinning = curWinnerSeat === partner;
    const last = trick.length === 3;
    const trickPts = trick.reduce((s, x) => s + pts(x.card), 0);
    const beating = legal.filter((c) => beatsCard(c, curWinnerCard, led, trump))
      .sort((a, b) => (pts(a) * 10 + a.r) - (pts(b) * 10 + b.r));
    const nonPoint = legal.filter((c) => pts(c) === 0);
    const discardPool = nonPoint.length ? nonPoint : legal;
    const nonTrumpDiscards = discardPool.filter((c) => !isTrump(c));
    const lowestDiscard = (nonTrumpDiscards.length ? nonTrumpDiscards : discardPool).slice().sort(byRankAsc)[0];
    const pointCards = legal.filter((c) => pts(c) > 0);
    const feedPool = pointCards.filter((c) => !isTrump(c));
    const feedCard = (feedPool.length ? feedPool : pointCards).slice().sort((a, b) => pts(b) - pts(a) || a.r - b.r)[0];

    // 对家当前最大：给对家喂分（对家牌够硬或我是最后一家）
    if (partnerWinning) {
      const strong = last || curWinnerCard.r >= 13 || isTrump(curWinnerCard);
      if (strong && feedCard && pts(feedCard) >= 5) return feedCard;
      return lowestDiscard;
    }
    // 对手当前最大：能赢就便宜赢下（有分 / 最后一家 / 对手牌不大）
    if (beating.length) {
      const w = beating[0];
      if (last || trickPts >= 5 || curWinnerCard.r <= 11) return w;
    }
    // 赢不了或不值得赢：垫最小非分牌（优先不浪费主牌）
    return lowestDiscard || legal[0];
  }

  /* =========================================================
     5. 状态与音频
     ========================================================= */
  function loadLS(key, fallback) {
    try { const v = localStorage.getItem(key); return v === null ? fallback : v; } catch (e) { return fallback; }
  }
  function saveLS(key, val) {
    try { localStorage.setItem(key, String(val)); } catch (e) { /* ignore */ }
  }

  const S = {
    phase: 'home',         // home | bid | redeal | xbox(划拨) | trump | dbox(倒拨) | bury | play | trickEnd | settle | matchEnd
    dealNo: 0,
    matchDeals: CFG.matchDeals,
    coins: [CFG.startCoins, CFG.startCoins, CFG.startCoins, CFG.startCoins], // 座位顺序：你/小幺/阿保/阿分
    hands: [[], [], [], []],
    kitty: [],
    kittyShown: false,
    buried: [],
    buryReveal: [],
    revealA: null,
    firstBidder: 0,
    turn: 0,
    bid: { high: 0, highSeat: -1, passed: [false, false, false, false], log: [] },
    doubling: { huabo: false, daobo: false, caller: null },
    trump: -1,
    declarer: -1,
    declarerPoints: 0,
    tricksPlayed: 0,
    trick: [],
    lastTrick: null,
    selected: [],
    settle: null,
    stats: { decDeals: 0, decWins: 0, defDeals: 0, defWins: 0, guangtou: 0, huabo: 0, daobo: 0 },
    bestNet: parseInt(loadLS(CFG.storage.best, ''), 10),
    muted: loadLS(CFG.storage.muted, '0') === '1',
    aiDelay: CFG.aiDelay,
    dealToken: 0,
    toastTimer: null,
  };
  const teamCoins = (team) => S.coins.reduce((s, c, i) => s + (teamOf(i) === team ? c : 0), 0);
  const teamMy = () => teamCoins('me');
  const teamOpp = () => teamCoins('opp');
  const autoDoubled = () => S.bid.high > CFG.autoDoubleOver;
  const multiplier = () => (S.doubling.huabo ? CFG.huaboMult : S.doubling.daobo ? CFG.daoboMult : autoDoubled() ? CFG.autoDoubleMult : 1);
  const defendersAreHuman = () => S.declarer >= 0 && !(teamOf(S.declarer) === 'me'); // 庄家是 小幺/阿分 → 闲家是 你+阿保
  const aiDefending = () => S.declarer >= 0 && teamOf(S.declarer) === 'me';      // 庄家是 你/阿保 → 闲家是 小幺+阿分
  if (Number.isNaN(S.bestNet)) S.bestNet = null;

  const audio = (() => {
    let actx = null, master = null, sfxBus = null, bgmBus = null, bgmRunning = false, bgmNext = 0, bgmStep = 0;
    function ensure() {
      if (actx) return true;
      try {
        const AC = window.AudioContext || window.webkitAudioContext;
        if (!AC) return false;
        actx = new AC();
        master = actx.createGain(); master.gain.value = S.muted ? 0 : 1; master.connect(actx.destination);
        sfxBus = actx.createGain(); sfxBus.gain.value = 0.9; sfxBus.connect(master);
        bgmBus = actx.createGain(); bgmBus.gain.value = 0.42; bgmBus.connect(master);
      } catch (e) { actx = null; return false; }
      return true;
    }
    function unlock() {
      if (!ensure()) return;
      if (actx.state === 'suspended') { try { actx.resume(); } catch (e) { /* ignore */ } }
      startBgm();
    }
    function setMuted(m) {
      if (!actx) return;
      try { master.gain.setTargetAtTime(m ? 0 : 1, actx.currentTime, 0.02); } catch (e) { /* ignore */ }
    }
    function tone(o) {
      if (!actx || S.muted) return;
      const { freq, freqEnd, type = 'sine', dur = 0.15, vol = 0.3, delay = 0, attack = 0.006, bus = sfxBus } = o;
      try {
        const t0 = actx.currentTime + Math.max(0, delay);
        const osc = actx.createOscillator(), g = actx.createGain();
        osc.type = type; osc.frequency.setValueAtTime(freq, t0);
        if (freqEnd) osc.frequency.exponentialRampToValueAtTime(Math.max(30, freqEnd), t0 + dur);
        g.gain.setValueAtTime(0.0001, t0);
        g.gain.exponentialRampToValueAtTime(Math.max(0.0002, vol), t0 + attack);
        g.gain.exponentialRampToValueAtTime(0.0001, t0 + dur);
        osc.connect(g); g.connect(bus); osc.start(t0); osc.stop(t0 + dur + 0.04);
      } catch (e) { /* ignore */ }
    }
    function noise(o) {
      if (!actx || S.muted) return;
      const { dur = 0.14, vol = 0.2, delay = 0, freq = 1400, q = 0.9 } = o;
      try {
        const t0 = actx.currentTime + Math.max(0, delay);
        const len = Math.max(1, Math.floor(actx.sampleRate * dur));
        const buf = actx.createBuffer(1, len, actx.sampleRate);
        const d = buf.getChannelData(0);
        for (let i = 0; i < len; i++) d[i] = (Math.random() * 2 - 1) * (1 - i / len);
        const src = actx.createBufferSource(); src.buffer = buf;
        const f = actx.createBiquadFilter(); f.type = 'bandpass'; f.frequency.value = freq; f.Q.value = q;
        const g = actx.createGain(); g.gain.value = vol;
        src.connect(f); f.connect(g); g.connect(sfxBus); src.start(t0);
      } catch (e) { /* ignore */ }
    }
    // 轻柔的滇西五声拨弦 BGM
    const MELODY = [
      587.33, 0, 659.25, 783.99, 880, 0, 783.99, 0,
      659.25, 0, 587.33, 659.25, 523.25, 0, 0, 0,
      880, 0, 783.99, 659.25, 587.33, 0, 659.25, 587.33,
      523.25, 0, 587.33, 659.25, 523.25, 0, 0, 0,
    ];
    const BASS = { 0: 146.83, 8: 196, 16: 164.81, 24: 196 };
    function bgmSchedule() {
      if (!actx || !bgmRunning) return;
      const STEP = 0.34;
      let guard = 0;
      while (bgmNext < actx.currentTime + 0.3 && guard++ < 8) {
        const i = bgmStep % 32;
        const delay = Math.max(0, bgmNext - actx.currentTime);
        if (MELODY[i]) tone({ freq: MELODY[i], type: 'triangle', dur: 0.36, vol: 0.11, delay, attack: 0.012, bus: bgmBus });
        if (BASS[i]) tone({ freq: BASS[i], type: 'sine', dur: 0.62, vol: 0.2, delay, attack: 0.02, bus: bgmBus });
        bgmNext += STEP; bgmStep++;
      }
    }
    function startBgm() {
      if (!actx || bgmRunning) return;
      bgmRunning = true; bgmNext = actx.currentTime + 0.15; bgmStep = 0;
      setInterval(bgmSchedule, 95);
    }
    const sfx = {
      click() { tone({ freq: 620, freqEnd: 840, type: 'triangle', dur: 0.08, vol: 0.2 }); },
      select() { tone({ freq: 760, type: 'triangle', dur: 0.07, vol: 0.18 }); },
      unselect() { tone({ freq: 520, type: 'triangle', dur: 0.07, vol: 0.15 }); },
      deal() { noise({ dur: 0.12, vol: 0.08, freq: 2200, q: 0.7 }); tone({ freq: 300, freqEnd: 420, type: 'sine', dur: 0.09, vol: 0.1 }); },
      play() { noise({ dur: 0.07, vol: 0.18, freq: 900, q: 0.8 }); tone({ freq: 210, freqEnd: 120, type: 'sine', dur: 0.1, vol: 0.18 }); },
      bid() { tone({ freq: 660, type: 'triangle', dur: 0.12, vol: 0.22 }); tone({ freq: 880, type: 'triangle', dur: 0.16, vol: 0.2, delay: 0.07 }); },
      pass() { tone({ freq: 380, freqEnd: 300, type: 'sine', dur: 0.1, vol: 0.14 }); },
      trump() { [523.25, 659.25, 783.99].forEach((f, i) => tone({ freq: f, type: 'triangle', dur: 0.2, vol: 0.2, delay: i * 0.06 })); },
      huabo() { [523.25, 659.25, 783.99, 1046.5, 1318.51].forEach((f, i) => tone({ freq: f, type: 'triangle', dur: 0.2, vol: 0.22, delay: i * 0.05 })); noise({ dur: 0.22, vol: 0.08, freq: 4200, q: 1 }); },
      daobo() { [659.25, 880, 1174.66].forEach((f, i) => tone({ freq: f, type: 'triangle', dur: 0.18, vol: 0.2, delay: i * 0.05 })); },
      collect() { noise({ dur: 0.08, vol: 0.08, freq: 3600, q: 1 }); tone({ freq: 880, type: 'triangle', dur: 0.1, vol: 0.16 }); tone({ freq: 1174.66, type: 'triangle', dur: 0.14, vol: 0.14, delay: 0.06 }); },
      trickWin() { tone({ freq: 523.25, type: 'triangle', dur: 0.14, vol: 0.18 }); tone({ freq: 784, type: 'triangle', dur: 0.18, vol: 0.16, delay: 0.06 }); },
      error() { tone({ freq: 170, freqEnd: 120, type: 'sawtooth', dur: 0.16, vol: 0.16 }); },
      turn() { tone({ freq: 880, type: 'sine', dur: 0.08, vol: 0.1 }); },
      dealWin() { [523.25, 659.25, 783.99, 1046.5].forEach((f, i) => tone({ freq: f, type: 'triangle', dur: 0.26, vol: 0.2, delay: i * 0.08 })); },
      dealLose() { [440, 349.23, 293.66, 220].forEach((f, i) => tone({ freq: f, type: 'triangle', dur: 0.28, vol: 0.16, delay: i * 0.1 })); },
      gong() { tone({ freq: 130, freqEnd: 70, type: 'sine', dur: 0.5, vol: 0.3 }); tone({ freq: 262, type: 'triangle', dur: 0.6, vol: 0.12 }); noise({ dur: 0.25, vol: 0.08, freq: 500, q: 0.6 }); },
      victory() {
        [523.25, 659.25, 783.99, 1046.5, 1318.51].forEach((f, i) => tone({ freq: f, type: 'triangle', dur: 0.32, vol: 0.22, delay: i * 0.09 }));
        [261.63, 392, 523.25].forEach((f) => tone({ freq: f, type: 'sine', dur: 0.9, vol: 0.1, delay: 0.44 }));
      },
      defeat() { [392, 329.63, 261.63, 196].forEach((f, i) => tone({ freq: f, type: 'triangle', dur: 0.32, vol: 0.16, delay: i * 0.11 })); },
    };
    return { unlock, setMuted, sfx };
  })();

  /* =========================================================
     6. DOM 引用
     ========================================================= */
  const $ = (sel) => document.querySelector(sel);
  const els = {
    stage: $('#stage'),
    home: $('#screen-home'), homeBest: $('#home-best'), btnStart: $('#btn-start'),
    btnHomeRules: $('#btn-home-rules'), btnHomeSound: $('#btn-home-sound'),
    game: $('#screen-game'), scoreMe: $('#score-me'), scoreOpp: $('#score-opp'),
    hudDeal: $('#hud-deal'), hudContract: $('#hud-contract'),
    btnGameRules: $('#btn-game-rules'), btnGameSound: $('#btn-game-sound'), btnGameHome: $('#btn-game-home'),
    centerInfo: $('#center-info'), trumpBadge: $('#trump-badge'), potPts: $('#pot-pts'), potNeed: $('#pot-need'),
    potBar: $('#pot-bar-fill'), kittyRow: $('#kitty-row'), bidLog: $('#bid-log'),
    actionPanel: $('#action-panel'), hand: $('#hand'), toast: $('#toast'),
    trickSlots: [$('#ts-0'), $('#ts-1'), $('#ts-2'), $('#ts-3')],
    seats: [null, $('#seat-1'), $('#seat-2'), $('#seat-3')],
    bubbles: [null, $('#bubble-1'), $('#bubble-2'), $('#bubble-3')],
    tags: [null, $('#tags-1'), $('#tags-2'), $('#tags-3')],
    counts: [null, $('#count-1'), $('#count-2'), $('#count-3')],
    settle: $('#overlay-settle'), settleResult: $('#settle-result'), settleSub: $('#settle-sub'), settleRows: $('#settle-rows'),
    settleMe: $('#settle-me'), settleOpp: $('#settle-opp'), btnNextDeal: $('#btn-next-deal'),
    settleCoins: $('#settle-coins'),
    stakeLine: $('#stake-line'), coinMe: $('#coin-me'), coinSeats: [null, $('#coins-1'), $('#coins-2'), $('#coins-3')],
    rules: $('#overlay-rules'), btnRulesClose: $('#btn-rules-close'),
    end: $('#overlay-end'), endTitle: $('#end-title'), endDesc: $('#end-desc'), endMe: $('#end-me'), endOpp: $('#end-opp'),
    endStats: $('#end-stats'), endCoins: $('#end-coins'), endExtra: $('#end-extra'), btnAgain: $('#btn-again'), btnBackHome: $('#btn-back-home'),
  };

  /* =========================================================
     7. 渲染辅助
     ========================================================= */
  function useIcon(icon) { return `<svg class="ico" aria-hidden="true"><use href="#${icon}"/></svg>`; }

  function pcHTML(card, cls, attrs) {
    if (!card) return '';
    if (card === 'back') return `<div class="pc back ${cls || ''}" ${attrs || ''}></div>`;
    const su = SUITS[card.s], pts = cardPoints(card);
    return `<div class="pc ${su.red ? 'red' : ''} ${cls || ''}" data-cid="${card.id}" ${attrs || ''}>
      <span class="pc-idx"><b>${rankName(card.r)}</b><i>${su.sym}</i></span>
      <span class="pc-big">${su.sym}</span>
      <span class="pc-idx br"><b>${rankName(card.r)}</b><i>${su.sym}</i></span>
      ${pts ? `<span class="pc-pts">${pts}分</span>` : ''}
    </div>`;
  }

  function showToast(text, kind, ms) {
    els.toast.textContent = text;
    els.toast.className = 'toast' + (kind ? ' ' + kind : '');
    clearTimeout(S.toastTimer);
    S.toastTimer = setTimeout(() => { els.toast.classList.add('hidden'); }, ms || 1600);
  }

  function setBubble(seat, text, think) {
    if (!seat) return;
    const b = els.bubbles[seat];
    if (!text) { b.className = 'seat-bubble'; b.textContent = ''; return; }
    b.textContent = text;
    b.className = 'seat-bubble show' + (think ? ' think' : '');
  }

  /* =========================================================
     8. 对局流程
     ========================================================= */
  function later(fn, ms) {
    const tok = S.dealToken;
    return setTimeout(() => { if (tok === S.dealToken) fn(); }, ms);
  }

  function startMatch() {
    audio.unlock();
    S.dealToken++;
    S.dealNo = 0;
    S.coins = [CFG.startCoins, CFG.startCoins, CFG.startCoins, CFG.startCoins];
    S.stats = { decDeals: 0, decWins: 0, defDeals: 0, defWins: 0, guangtou: 0, huabo: 0, daobo: 0 };
    S.firstBidder = 0;
    S.settle = null;
    els.home.classList.add('hidden');
    els.end.classList.add('hidden');
    els.settle.classList.add('hidden');
    els.game.classList.remove('hidden');
    audio.sfx.click();
    startDeal();
  }

  function startDeal() {
    S.dealToken++;
    S.dealNo++;
    const deck = shuffle(makeDeck());
    S.hands = [[], [], [], []];
    for (let i = 0; i < 12; i++) for (let p = 0; p < 4; p++) S.hands[p].push(deck.pop()); // 逆时针发牌
    S.kitty = deck.splice(0, 4);
    S.hands.forEach((h) => sortHand(h, null));
    S.trump = -1; S.declarer = -1; S.declarerPoints = 0; S.tricksPlayed = 0;
    S.trick = []; S.lastTrick = null; S.selected = [];
    S.doubling = { huabo: false, daobo: false, caller: null };
    S.kittyShown = false; S.buried = []; S.buryReveal = []; S.revealA = null; S.settle = null;
    S.bid = { high: 0, highSeat: -1, passed: [false, false, false, false], log: [] };
    S.turn = S.firstBidder;
    S.phase = 'bid';
    audio.sfx.deal();
    render();
    if (S.turn !== 0) scheduleAiBid();
  }

  function bidNext() { return S.bid.high === 0 ? CFG.startBid : S.bid.high + CFG.bidStep; }

  function doBid(seat, amount) {
    if (S.phase !== 'bid' || S.turn !== seat) return false;
    const b = S.bid;
    const next = bidNext();
    if (amount !== 0) {
      // 允许跳叫：不低于下一档、5 的倍数、不超过 100
      if (amount < next || amount > CFG.maxBid || amount % CFG.bidStep !== 0) return false;
      if (amount === CFG.maxBid && !S.hands[seat].some((c) => c.r === 14)) {
        if (seat === 0) showToast('叫 100 分须亮出主牌 A，但你手中没有 A', 'bad');
        return false;
      }
      b.high = amount; b.highSeat = seat;
      b.log.push({ seat, type: 'bid', amount });
      audio.sfx.bid();
    } else {
      b.passed[seat] = true;
      b.log.push({ seat, type: 'pass' });
      audio.sfx.pass();
    }
    // 结束判定
    if (b.highSeat >= 0 && b.high >= CFG.maxBid) { endBidding(); return true; }
    const active = [0, 1, 2, 3].filter((p) => !b.passed[p]);
    if (b.highSeat >= 0 && active.length <= 1) { endBidding(); return true; }
    if (b.highSeat < 0 && active.length === 0) {
      S.phase = 'redeal';
      render();
      showToast('四家都不叫，重新发牌', 'warn', 1300);
      later(() => { S.firstBidder = nextSeat(S.firstBidder); startDeal(); }, 1200);
      return true;
    }
    let t = nextSeat(seat);
    while (b.passed[t]) t = nextSeat(t);
    S.turn = t;
    render();
    if (t !== 0) scheduleAiBid();
    return true;
  }

  function scheduleAiBid() {
    later(() => {
      if (S.phase !== 'bid' || S.turn === 0) return;
      const seat = S.turn;
      const amt = aiBidAmount(S.hands[seat], bidNext());
      const ok = doBid(seat, amt);
      if (!ok) doBid(seat, 0); // 兜底：任何异常叫分都不允许卡住流程
    }, S.aiDelay + 120);
  }

  function endBidding() {
    S.declarer = S.bid.highSeat;
    S.turn = S.declarer;
    if (S.bid.high > CFG.autoDoubleOver) {
      // 叫分大于 85：本副自动翻两倍（×3，等同自动划拨），闲家不再划拨/倒拨
      S.phase = 'trump';
      render();
      showToast(`叫分 ${S.bid.high} 分 > ${CFG.autoDoubleOver}：本副自动翻两倍（×${CFG.autoDoubleMult}）`, 'warn', 1900);
      if (S.declarer !== 0) later(() => { if (S.phase === 'trump') chooseTrump(aiChooseTrumpSuit(S.hands[S.declarer], S.bid.high)); }, S.aiDelay + 150);
      return;
    }
    S.phase = 'xbox';              // 划拨窗口：庄家未定主前，闲家可喊「划拨」
    render();
    if (aiDefending()) {
      later(() => { if (S.phase === 'xbox') aiHuaboStep(); }, S.aiDelay + 150);
    }
  }
  function aiHuaboStep() {
    if (S.phase !== 'xbox') return;
    const dec = aiDecideDouble('huabo', null);
    if (dec && dec.yes) {
      S.doubling.huabo = true; S.doubling.caller = dec.seat;
      audio.sfx.huabo();
      render();
      showToast(`${SHORT[dec.seat]} 喊「划拨」！庄家未定主，底注翻两倍（×${CFG.huaboMult}）`, 'warn', 1600);
      later(() => { if (S.phase === 'xbox') goTrumpPhase(); }, S.aiDelay > 200 ? 900 : 60);
    } else {
      goTrumpPhase();
    }
  }
  function goTrumpPhase() {
    if (S.phase !== 'xbox') return;
    S.phase = 'trump';
    S.turn = S.declarer;
    render();
    if (S.declarer !== 0) {
      later(() => { if (S.phase === 'trump') chooseTrump(aiChooseTrumpSuit(S.hands[S.declarer], S.bid.high)); }, S.aiDelay + 150);
    }
  }
  // 玩家（闲家方）决定划拨 / 不划拨
  function actHuabo(yes) {
    if (S.phase !== 'xbox' || !defendersAreHuman()) return false;
    if (yes) {
      S.doubling.huabo = true; S.doubling.caller = 0;
      audio.sfx.huabo();
      showToast(`划拨！庄家未定主，本副底注翻两倍（×${CFG.huaboMult}）`, 'warn', 1600);
    } else audio.sfx.click();
    render();
    goTrumpPhase();
    return true;
  }
  // AI 闲家（小幺/阿分）决定倒拨
  function aiDaoboStep() {
    if (S.phase !== 'dbox') return;
    const dec = aiDecideDouble('daobo', S.trump);
    if (dec && dec.yes) {
      S.doubling.daobo = true; S.doubling.caller = dec.seat;
      audio.sfx.daobo();
      render();
      showToast(`${SHORT[dec.seat]} 喊「倒拨」！庄家已定主，底注翻一倍（×${CFG.daoboMult}）`, 'warn', 1600);
      later(() => { if (S.phase === 'dbox') startBuryPhase(); }, S.aiDelay > 200 ? 900 : 60);
    } else startBuryPhase();
  }
  // 玩家（闲家方）决定倒拨 / 不倒拨
  function actDaobo(yes) {
    if (S.phase !== 'dbox' || !defendersAreHuman() || S.doubling.huabo) return false;
    if (yes) {
      S.doubling.daobo = true; S.doubling.caller = 0;
      audio.sfx.daobo();
      showToast(`倒拨！本副底注翻一倍（×${CFG.daoboMult}）`, 'warn', 1600);
    } else audio.sfx.click();
    startBuryPhase();
    return true;
  }
  function startBuryPhase() {
    if (S.phase !== 'dbox' && S.phase !== 'trump') return;
    S.phase = 'bury';
    S.selected = [];
    render();
    if (S.declarer !== 0) {
      later(() => { if (S.phase === 'bury' && S.declarer !== 0) aiDoBury(); }, S.aiDelay + 350);
    }
  }

  function chooseTrump(suit) {
    if (S.phase !== 'trump') return false;
    const d = S.declarer;
    if (S.bid.high >= CFG.maxBid) {
      const hasA = S.hands[d].some((c) => c.s === suit && c.r === 14);
      if (!hasA) {
        if (d === 0) { showToast('叫 100 分须亮出主牌 A，请选择手中有 A 的花色', 'bad'); audio.sfx.error(); }
        return false;
      }
      S.revealA = { seat: d, card: mkCard(suit, 14) };
    }
    S.trump = suit;
    // 记录主牌并收底牌
    S.hands[d] = S.hands[d].concat(S.kitty);
    sortHand(S.hands[d], suit);
    S.kittyShown = d === 0;        // 只有你是庄家时才明牌看底
    audio.sfx.trump();
    if (S.revealA) showToast('叫 100 分！亮出主牌 A：' + cardLabel(S.revealA.card), 'warn', 1900);
    if (!S.doubling.huabo && !autoDoubled()) {
      // 倒拨窗口：庄家已定主，闲家可喊「倒拨」（与划拨二选一）
      S.phase = 'dbox';
      render();
      if (aiDefending()) later(() => { if (S.phase === 'dbox') aiDaoboStep(); }, S.aiDelay + 150);
    } else {
      startBuryPhase();
    }
    return true;
  }

  function aiDoBury() {
    const d = S.declarer;
    const cards = aiBuryCards(S.hands[d], S.trump);
    finishBury(d, cards);
  }

  function toggleSelect(cid) {
    if (S.phase !== 'bury' || S.declarer !== 0) return;
    const card = S.hands[0].find((c) => c.id === cid);
    if (!card) return;
    if (BURY_FORBIDDEN(card)) {
      showToast(`${cardLabel(card)} 是分牌（A/10/5），不能埋底`, 'bad');
      audio.sfx.error();
      return;
    }
    const i = S.selected.indexOf(cid);
    if (i >= 0) { S.selected.splice(i, 1); audio.sfx.unselect(); }
    else {
      if (S.selected.length >= 4) { showToast('只能埋 4 张', 'warn'); audio.sfx.error(); return; }
      S.selected.push(cid); audio.sfx.select();
    }
    render();
  }

  function confirmBury() {
    if (S.phase !== 'bury' || S.declarer !== 0) return false;
    if (S.selected.length !== 4) { showToast('请选满 4 张再埋底', 'warn'); audio.sfx.error(); return false; }
    const cards = S.selected.map((id) => S.hands[0].find((c) => c.id === id)).filter(Boolean);
    if (cards.length !== 4) return false;
    if (cards.some(BURY_FORBIDDEN)) { showToast('A、10、5 不能埋底', 'bad'); audio.sfx.error(); return false; }
    finishBury(0, cards);
    return true;
  }

  function finishBury(seat, cards) {
    const ids = new Set(cards.map((c) => c.id));
    S.hands[seat] = S.hands[seat].filter((c) => !ids.has(c.id));
    sortHand(S.hands[seat], S.trump);
    S.buried = cards.slice();
    S.buryReveal = cards.filter((c) => c.s === S.trump);
    S.kittyShown = false;
    S.selected = [];
    S.phase = 'play';
    S.trick = [];
    S.lastTrick = null;
    S.tricksPlayed = 0;
    S.turn = S.declarer;            // 庄家先出
    audio.sfx.click();
    render();
    if (S.buryReveal.length) showToast('庄家埋入主牌：' + S.buryReveal.map(cardLabel).join('、') + '（亮明）', 'warn', 1800);
    if (S.turn !== 0) scheduleAiPlay();
  }

  function playCard(seat, cid) {
    if (S.phase !== 'play' || S.turn !== seat) return false;
    const hand = S.hands[seat];
    const idx = hand.findIndex((c) => c.id === cid);
    if (idx < 0) return false;
    const card = hand[idx];
    const legal = legalPlays(hand, S.trick);
    if (!legal.some((c) => c.id === cid)) {
      if (seat === 0) {
        const ledSuit = SUITS[S.trick[0].card.s];
        showToast(`必须跟出 ${ledSuit.sym} ${ledSuit.name}`, 'bad');
        audio.sfx.error();
      }
      return false;
    }
    hand.splice(idx, 1);
    S.trick.push({ seat, card });
    audio.sfx.play();
    if (S.trick.length === 4) {
      const winner = trickWinner(S.trick, S.trump);
      const pts = S.trick.reduce((s, t) => s + cardPoints(t.card), 0);
      const decWon = teamOf(winner) === teamOf(S.declarer);
      if (decWon) S.declarerPoints += pts;
      S.lastTrick = { cards: S.trick.slice(), winner, pts, decWon };
      S.tricksPlayed += 1;
      S.phase = 'trickEnd';
      render();
      if (pts > 0) audio.sfx.collect(); else audio.sfx.trickWin();
      later(() => afterTrick(winner), S.aiDelay > 120 ? 1150 : 90);
      return true;
    }
    S.turn = nextSeat(seat);
    render();
    if (S.turn !== 0) scheduleAiPlay();
    else audio.sfx.turn();
    return true;
  }

  function scheduleAiPlay() {
    later(() => {
      if (S.phase !== 'play' || S.turn === 0) return;
      const seat = S.turn;
      const card = aiChooseCard(S.hands[seat], S.trick, seat, { trump: S.trump, declarer: S.declarer });
      if (card) playCard(seat, card.id);
    }, S.aiDelay + Math.random() * 220);
  }

  function afterTrick(winner) {
    if (S.phase !== 'trickEnd') return;
    S.trick = [];
    S.lastTrick = null;
    S.turn = winner;
    if (S.tricksPlayed >= 12) { settleDeal(); return; }
    S.phase = 'play';
    render();
    if (S.turn !== 0) scheduleAiPlay();
    else audio.sfx.turn();
  }

  function settleDeal() {
    const bid = S.bid.high;
    const dec = S.declarer;
    const D = S.declarerPoints;
    const defPts = 100 - D;
    const decIsMe = teamOf(dec) === 'me';
    const made = D >= bid;
    const guangtou = made && defPts === 0;
    const mult = multiplier();
    const auto = autoDoubled();
    const baseUnit = guangtou ? CFG.guangtouStake : CFG.baseStake; // 每位玩家底注：普通 1 / 光头 4
    const unit = baseUnit * mult;                                   // 底注 × 加倍倍数（划拨/倒拨/高价自动）
    const extra = guangtou ? CFG.guangtouExtra : 0;                 // 光头加罚：闲家每人多出 10 金币
    const each = unit + extra;                                      // 每位玩家实际金币变动
    const winnerTeam = made ? teamOf(dec) : (decIsMe ? 'opp' : 'me');
    const before = S.coins.slice();
    for (let seat = 0; seat < 4; seat++) {
      S.coins[seat] += teamOf(seat) === winnerTeam ? each : -each;
    }
    if (decIsMe) { S.stats.decDeals++; if (made) S.stats.decWins++; }
    else { S.stats.defDeals++; if (!made) S.stats.defWins++; }
    if (guangtou) S.stats.guangtou++;
    if (S.doubling.huabo) S.stats.huabo++;
    if (S.doubling.daobo) S.stats.daobo++;
    const delta = winnerTeam === 'me' ? each : -each;              // 我方每人 ±each
    S.settle = {
      bid, declarer: dec, decIsMe, points: D, defPts, made, guangtou,
      mult, auto, huabo: S.doubling.huabo, daobo: S.doubling.daobo, baseUnit, unit, extra, each, winnerTeam, delta,
      before, coins: S.coins.slice(), teamMe: teamMy(), teamOpp: teamOpp(),
      dealNo: S.dealNo, lastDeal: S.dealNo >= S.matchDeals,
    };
    S.phase = 'settle';
    render();
    fillSettle();
    els.settle.classList.remove('hidden');
    if (guangtou) audio.sfx.gong();
    setTimeout(() => audio.sfx[winnerTeam === 'me' ? 'dealWin' : 'dealLose'](), 120);
  }

  function fillSettle() {
    const st = S.settle;
    if (!st) return;
    const decName = NAMES[st.declarer], partnerName = NAMES[partnerOf(st.declarer)];
    els.settleResult.textContent = st.made ? '庄家守住！' : '闲家抓下！';
    els.settleResult.classList.toggle('lose', st.winnerTeam !== 'me');
    els.settleSub.textContent = `庄家方（${decName} + ${partnerName}）吃到 ${st.points} 分，${st.made ? '达到' : '未达'} 叫分 ${st.bid} 分${st.guangtou ? ' · 闲家一分未得，光头！' : ''}`;
    const multTxt = st.huabo ? `划拨 ×${CFG.huaboMult}` : st.daobo ? `倒拨 ×${CFG.daoboMult}`
      : st.auto ? `叫分>${CFG.autoDoubleOver} 自动翻两倍 ×${CFG.autoDoubleMult}` : '无加倍';
    const baseTxt = st.guangtou ? `光头底注 ${CFG.guangtouStake}` : `底注 ${CFG.baseStake}`;
    const myEach = st.delta > 0 ? '+' + st.each : '-' + st.each;
    const opEach = st.delta > 0 ? '-' + st.each : '+' + st.each;
    els.settleRows.innerHTML = `
      <div class="srow"><span>叫分 / 庄家</span><b class="gold">${st.bid} 分 · ${decName}</b></div>
      <div class="srow"><span>庄家方吃到</span><b>${st.points} 分（闲家 ${st.defPts} 分）</b></div>
      <div class="srow"><span>底注 × 加倍</span><b>${baseTxt} × ${st.mult}（${multTxt}）= 每人 <em class="gold">${st.unit}</em> 金币</b></div>
      ${st.guangtou ? `<div class="srow"><span>光头加罚</span><b>闲家每人多出 <em class="minus">${st.extra}</em> 金币</b></div>` : ''}
      <div class="srow"><span>金币变动</span><b>我方每人 <em class="${st.delta > 0 ? 'plus' : 'minus'}">${myEach}</em> · 对方每人 <em class="${st.delta > 0 ? 'minus' : 'plus'}">${opEach}</em></b></div>`;
    els.settleCoins.innerHTML = `金币：<b>你 ${st.coins[0]}</b> · <b>阿保 ${st.coins[2]}</b> ｜ <b>小幺 ${st.coins[1]}</b> · <b>阿分 ${st.coins[3]}</b>`;
    els.settleMe.textContent = String(st.teamMe);
    els.settleOpp.textContent = String(st.teamOpp);
    els.btnNextDeal.textContent = st.lastDeal ? '查看总成绩' : '下一副';
  }

  function nextDeal() {
    if (S.phase !== 'settle') return;
    els.settle.classList.add('hidden');
    if (S.dealNo >= S.matchDeals) { endMatch(); return; }
    S.firstBidder = nextSeat(S.firstBidder);
    startDeal();
  }

  function endMatch() {
    S.dealToken++;
    S.phase = 'matchEnd';
    const myTotal = teamMy(), oppTotal = teamOpp();
    const diff = myTotal - 2 * CFG.startCoins;      // 我方净胜金币
    let title = '我方获胜', desc = '', lose = false;
    const nDeals = S.matchDeals;
    if (diff > 0) { title = '我方获胜'; desc = `${nDeals} 副牌战罢，你和阿保净胜 ${diff} 金币，配合默契！`; }
    else if (diff < 0) { title = '惜败'; lose = true; desc = `${nDeals} 副牌战罢，我方净负 ${-diff} 金币，再来一局扳回来！`; }
    else { title = '平局'; desc = `${nDeals} 副牌战罢，双方金币打平。`; }
    els.endTitle.textContent = title;
    els.endTitle.classList.toggle('lose', lose);
    els.endDesc.textContent = desc;
    els.endMe.textContent = String(myTotal);
    els.endOpp.textContent = String(oppTotal);
    els.endCoins.innerHTML = `金币：<b>你 ${S.coins[0]}</b> · <b>阿保 ${S.coins[2]}</b> ｜ <b>小幺 ${S.coins[1]}</b> · <b>阿分 ${S.coins[3]}</b>`;
    els.endExtra.textContent = `闲家加倍：划拨 ${S.stats.huabo} 次 · 倒拨 ${S.stats.daobo} 次`;
    els.endStats.innerHTML = `
      <div class="end-stat"><b>${S.stats.decDeals}</b><span>做庄副数</span></div>
      <div class="end-stat"><b>${S.stats.decWins}</b><span>做庄守住</span></div>
      <div class="end-stat"><b>${S.stats.defDeals}</b><span>做闲副数</span></div>
      <div class="end-stat"><b>${S.stats.defWins}</b><span>做闲抓下</span></div>`;
    if (S.bestNet === null || diff > S.bestNet) {
      S.bestNet = diff;
      saveLS(CFG.storage.best, diff);
    }
    els.homeBest.textContent = bestText();
    els.end.classList.remove('hidden');
    audio.sfx[diff > 0 ? 'victory' : 'defeat']();
  }

  function bestText() {
    if (S.bestNet === null) return '—';
    return (S.bestNet > 0 ? '净胜 +' + S.bestNet + ' 金币' : S.bestNet < 0 ? '净负 ' + S.bestNet + ' 金币' : '平局');
  }

  function goHome() {
    S.dealToken++;
    S.phase = 'home';
    els.game.classList.add('hidden');
    els.end.classList.add('hidden');
    els.settle.classList.add('hidden');
    els.rules.classList.add('hidden');
    els.home.classList.remove('hidden');
    els.homeBest.textContent = bestText();
  }

  /* =========================================================
     9. 渲染
     ========================================================= */
  function render() {
    if (S.phase === 'home') return;
    // ---- 顶栏 / 金币 ----
    els.scoreMe.textContent = String(teamMy());
    els.scoreOpp.textContent = String(teamOpp());
    els.coinMe.textContent = String(S.coins[0]);
    els.hudDeal.textContent = `第${Math.min(S.dealNo, S.matchDeals)}/${S.matchDeals}副`;
    els.hudContract.textContent = S.bid.high > 0 ? `叫${S.bid.high}分` : '叫分中';
    if (els.stakeLine) {
      els.stakeLine.textContent = S.doubling.huabo ? `底注 ×${CFG.huaboMult} · 划拨`
        : S.doubling.daobo ? `底注 ×${CFG.daoboMult} · 倒拨`
        : autoDoubled() ? `底注 ×${CFG.autoDoubleMult} · 高价翻倍`
        : '底注 ×1';
      els.stakeLine.classList.toggle('doubled', S.doubling.huabo || S.doubling.daobo || autoDoubled());
    }

    // ---- 中央信息 ----
    if (S.trump >= 0) {
      const su = SUITS[S.trump];
      els.trumpBadge.textContent = `主 ${su.sym}`;
      els.trumpBadge.classList.toggle('red', su.red);
    } else {
      els.trumpBadge.textContent = '主 —';
      els.trumpBadge.classList.remove('red');
    }
    els.potPts.textContent = String(S.declarerPoints);
    els.potNeed.textContent = S.bid.high > 0 ? String(S.bid.high) : '—';
    els.potBar.style.width = (S.bid.high > 0 ? clamp((S.declarerPoints / S.bid.high) * 100, 0, 100) : 0) + '%';

    // ---- 对手座位 ----
    for (let seat = 1; seat <= 3; seat++) {
      const isDec = S.declarer >= 0;
      let tags = '';
      if (isDec) {
        if (seat === S.declarer) tags = '<span class="stag zhuang">庄家</span>';
        else if (seat === partnerOf(S.declarer)) tags = '<span class="stag zhufang">庄家方</span>';
        else tags = '<span class="stag xian">闲家</span>';
      } else if (S.phase === 'bid' && S.bid.high > 0) {
        tags = `<span class="stag mock">叫 ${S.bid.high} 分</span>`;
      }
      els.tags[seat].innerHTML = tags;
      const n = S.hands[seat].length;
      els.counts[seat].textContent = S.phase === 'bid' || S.phase === 'trump' || S.phase === 'play' || S.phase === 'trickEnd' || S.phase === 'bury' ? `${n} 张` : '';
      els.counts[seat].style.display = (n > 0 && S.phase !== 'settle' && S.phase !== 'matchEnd') ? '' : 'none';
      if (els.coinSeats[seat]) els.coinSeats[seat].innerHTML = `<i class="coin-ico"></i><b>${S.coins[seat]}</b>`;
      // 气泡
      let bubble = '', think = false;
      if (S.phase === 'bid') {
        if (S.turn === seat) { bubble = '思考中…'; think = true; }
        else {
          for (let i = S.bid.log.length - 1; i >= 0; i--) {
            if (S.bid.log[i].seat === seat) {
              bubble = S.bid.log[i].type === 'bid' ? `叫 ${S.bid.log[i].amount}` : '不叫';
              break;
            }
          }
        }
      } else if (S.phase === 'xbox') {
        if (S.doubling.caller === seat && S.doubling.huabo) bubble = `划拨 ×${CFG.huaboMult}！`;
        else if (aiDefending() && S.doubling.caller === null && (seat === 1 || seat === 3)) { bubble = '考虑划拨…'; think = true; }
      } else if (S.phase === 'dbox') {
        if (S.doubling.caller === seat && S.doubling.daobo) bubble = `倒拨 ×${CFG.daoboMult}！`;
        else if (aiDefending() && !S.doubling.huabo && S.doubling.caller === null && (seat === 1 || seat === 3)) { bubble = '考虑倒拨…'; think = true; }
      } else if (S.phase === 'trump' && seat === S.declarer) { bubble = '选主…'; think = true; }
      else if (S.phase === 'bury' && seat === S.declarer) { bubble = '埋底…'; think = true; }
      else if (S.phase === 'play' && S.turn === seat) { bubble = '出牌中…'; think = true; }
      setBubble(seat, bubble, think);
      // 当前行动高亮
      els.seats[seat].classList.toggle('turn', (S.phase === 'bid' || S.phase === 'play') && S.turn === seat);
    }

    // ---- 出牌区（缓存 key：内容不变不重建，避免重复播放入场动画）----
    const winningSeat = (S.phase === 'trickEnd' && S.lastTrick) ? S.lastTrick.winner : -1;
    for (let seat = 0; seat < 4; seat++) {
      const slotEl = els.trickSlots[seat];
      let card = null;
      if (S.lastTrick) {
        const t = S.lastTrick.cards.find((x) => x.seat === seat);
        if (t) card = t.card;
      } else {
        const t = S.trick.find((x) => x.seat === seat);
        if (t) card = t.card;
      }
      const showPts = card && winningSeat === seat && S.lastTrick.pts > 0;
      const key = (card ? card.id : '') + (winningSeat === seat ? '|w' : '') + (showPts ? '|p' + S.lastTrick.pts : '');
      if (slotEl.dataset.key !== key) {
        slotEl.dataset.key = key;
        let html = card ? pcHTML(card) : '';
        if (showPts) html += `<span class="pts-float">+${S.lastTrick.pts}分</span>`;
        slotEl.innerHTML = html;
      }
      slotEl.classList.toggle('win', winningSeat === seat && !!card);
    }

    // ---- 底牌区（缓存 key 防止选牌时闪烁）----
    let kittyHTML = '';
    if (S.phase === 'bury' || S.phase === 'dbox') {
      if (S.kittyShown) { // 你是庄家：展示 4 张底牌
        kittyHTML = '<span class="kitty-label">底牌</span>' + S.kitty.map((c) => pcHTML(c, 'mini')).join('');
      } else {
        kittyHTML = '<span class="kitty-label">庄家收底牌</span>' + ['', '', '', ''].map(() => pcHTML('back', 'mini')).join('');
      }
    } else if ((S.phase === 'play' || S.phase === 'trickEnd' || S.phase === 'settle') && S.buried.length) {
      kittyHTML = '<span class="kitty-label">底牌</span>' + ['', '', '', ''].map(() => pcHTML('back', 'mini')).join('');
    }
    if (els.kittyRow.dataset.key !== kittyHTML) {
      els.kittyRow.dataset.key = kittyHTML;
      els.kittyRow.innerHTML = kittyHTML;
    }

    // ---- 叫分记录 / 亮牌备注 ----
    let logLines = [];
    if (S.bid.log.length) {
      logLines.push(S.bid.log.map((l) => `<b>${SHORT[l.seat]}</b> ${l.type === 'bid' ? '叫 ' + l.amount : '不叫'}`).join(' · '));
    }
    if (S.revealA) logLines.push(`<b>${SHORT[S.revealA.seat]}</b> 叫 100 分，亮出主牌 A：<b>${cardLabel(S.revealA.card)}</b>`);
    if (S.doubling.huabo) logLines.push(`闲家【划拨】底注翻两倍，金币输赢 <b>×${CFG.huaboMult}</b>${S.doubling.caller > 0 ? '（' + SHORT[S.doubling.caller] + ' 喊）' : ''}`);
    if (S.doubling.daobo) logLines.push(`闲家【倒拨】底注翻一倍，金币输赢 <b>×${CFG.daoboMult}</b>${S.doubling.caller > 0 ? '（' + SHORT[S.doubling.caller] + ' 喊）' : ''}`);
    if (autoDoubled()) logLines.push(`叫分 ${S.bid.high} &gt; ${CFG.autoDoubleOver}：本副<b>自动翻两倍 ×${CFG.autoDoubleMult}</b>（闲家不再划拨/倒拨）`);
    if (S.buryReveal.length) logLines.push(`庄家埋入主牌（亮明）：<b>${S.buryReveal.map(cardLabel).join('、')}</b>`);
    els.bidLog.innerHTML = logLines.join('<br>');

    // ---- 操作区 ----
    els.actionPanel.innerHTML = actionPanelHTML();

    // ---- 手牌 ----
    renderHand();
  }

  function actionPanelHTML() {
    const dots = '<span class="think-dots"><i></i><i></i><i></i></span>';
    if (S.phase === 'bid') {
      if (S.turn === 0) {
        // 叫分规则：第一家可从 70 起叫任意分值（70/75/80/85/90/95/100），之后必须比前一家高（每次至少 +5，可跳叫）
        const highTxt = S.bid.high > 0 ? `${SHORT[S.bid.highSeat]} 叫 ${S.bid.high} 分` : '尚无人叫分';
        const min = Math.max(CFG.startBid, S.bid.high + CFG.bidStep);
        const hasAce = S.hands[0].some((c) => c.r === 14);
        const opts = [];
        for (let v = min; v <= CFG.maxBid; v += CFG.bidStep) opts.push(v);
        const btns = opts.map((v) => {
          const dis = v === CFG.maxBid && !hasAce;
          return `<button class="act-btn primary bid-opt" data-act="bid" data-amt="${v}" ${dis ? 'disabled' : ''}>${v}</button>`;
        }).join('');
        let sub = `当前：${highTxt} · 可叫更高分值（+${CFG.bidStep} 起）`;
        if (opts.some((v) => v > CFG.autoDoubleOver)) sub += ` · 叫分>${CFG.autoDoubleOver} 自动翻两倍`;
        if (opts.includes(CFG.maxBid) && !hasAce) sub = `当前：${highTxt} · 叫 100 须亮主牌 A（你手中无 A）`;
        else if (!opts.length) sub = '已到最高 100 分';
        return `<div class="act-hint">轮到你叫分<small>${sub}</small></div>
          <div class="act-btns bid-row"><button class="act-btn ghost bid-pass" data-act="bid-pass">不叫</button>${btns}</div>`;
      }
      return `<div class="act-hint">${SHORT[S.turn]} 叫分中${dots}</div>`;
    }
    if (S.phase === 'redeal') return `<div class="act-hint">四家都不叫，重新发牌…</div>`;
    if (S.phase === 'xbox') {
      if (defendersAreHuman()) {
        return `<div class="act-hint">你是闲家：可喊「划拨」加倍！<small>庄家 ${NAMES[S.declarer]}（叫 ${S.bid.high} 分）还没叫主 · 底注翻两倍 ×${CFG.huaboMult} · 与倒拨二选一</small></div>
          <div class="act-btns"><button class="act-btn ghost" data-act="huabo-no">不划拨</button><button class="act-btn primary" data-act="huabo-yes">划拨 ×${CFG.huaboMult}</button></div>`;
      }
      return `<div class="act-hint">闲家考虑是否「划拨」…${dots}</div>`;
    }
    if (S.phase === 'dbox') {
      if (defendersAreHuman()) {
        const su = SUITS[S.trump];
        return `<div class="act-hint">庄家已定主 <span class="${su.red ? 'suit-red' : 'suit-black'}">${su.sym} ${su.name}</span>：闲家可喊「倒拨」！<small>底注翻一倍 ×${CFG.daoboMult} · 之前未划拨，倒拨只此一次</small></div>
          <div class="act-btns"><button class="act-btn ghost" data-act="daobo-no">不倒拨</button><button class="act-btn primary" data-act="daobo-yes">倒拨 ×${CFG.daoboMult}</button></div>`;
      }
      return `<div class="act-hint">闲家考虑是否「倒拨」…${dots}</div>`;
    }
    if (S.phase === 'trump') {
      if (S.declarer === 0) {
        const isMax = S.bid.high >= CFG.maxBid;
        const btns = SUITS.map((su, s) => {
          const cards = S.hands[0].filter((c) => c.s === s);
          const pts = cards.reduce((sum, c) => sum + cardPoints(c), 0);
          const hasA = cards.some((c) => c.r === 14);
          const dis = isMax && !hasA;
          return `<button class="suit-btn ${su.red ? 'red' : ''}" data-act="trump" data-suit="${s}" ${dis ? 'disabled' : ''}>
            <span class="sb-top">${su.sym}<i>${cards.length}张</i></span>
            <span class="sb-sub">${su.name}${isMax ? (hasA ? ' · 有A可亮' : ' · 无A') : (pts ? ' · ' + pts + '分' : '')}</span>
          </button>`;
        }).join('');
        return `<div class="act-hint">你是庄家（叫 ${S.bid.high} 分）：选择主牌花色<small>${isMax ? '叫 100 分须选择手中有 A 的花色，并亮出主牌 A' : '主牌可压副牌；选主后收 4 张底牌'}</small></div>
          <div class="act-btns">${btns}</div>`;
      }
      return `<div class="act-hint">${SHORT[S.declarer]} 选择主牌中${dots}</div>`;
    }
    if (S.phase === 'bury') {
      if (S.declarer === 0) {
        const n = S.selected.length;
        const trumpCount = S.selected.filter((id) => { const c = S.hands[0].find((x) => x.id === id); return c && c.s === S.trump; }).length;
        return `<div class="act-hint">选 4 张埋底（已选 ${n}/4）<small>A、10、5 不能埋${trumpCount ? ' · 已选 ' + trumpCount + ' 张主牌，埋底时会亮明' : ' · 埋主牌将亮明'}</small></div>
          <div class="act-btns"><button class="act-btn primary" data-act="bury-confirm" ${n === 4 ? '' : 'disabled'}>埋底，开始出牌</button></div>`;
      }
      return `<div class="act-hint">${SHORT[S.declarer]} 选 4 张埋底中${dots}</div>`;
    }
    if (S.phase === 'play') {
      if (S.turn === 0) {
        if (!S.trick.length) {
          return `<div class="act-hint">轮到你领出（庄家先出）<small>点手牌出牌；本轮最大者收分并领出下一轮</small></div>`;
        }
        const led = SUITS[S.trick[0].card.s];
        const mustFollow = S.hands[0].some((c) => c.s === led.s);
        return `<div class="act-hint">轮到你跟牌：本轮是 <span class="${led.red ? 'suit-red' : 'suit-black'}">${led.sym} ${led.name}</span><small>${mustFollow ? '有同花色必须跟出（暗色牌不能出）' : '你缺这门，可出任意牌或用主牌杀'}</small></div>`;
      }
      return `<div class="act-hint">${SHORT[S.turn]} 出牌中${dots}</div>`;
    }
    if (S.phase === 'trickEnd' && S.lastTrick) {
      const lt = S.lastTrick;
      const winSide = teamOf(lt.winner) === teamOf(S.declarer) ? '庄家方' : '闲家';
      return `<div class="act-hint">${SHORT[lt.winner]} 收走本轮${lt.pts ? ` · ${lt.pts} 分` : ''}<small>${winSide}拿到这 ${lt.pts || 0} 分</small></div>`;
    }
    return '<div class="act-hint"></div>';
  }

  function renderHand() {
    const phase = S.phase;
    const hand = S.hands[0];
    if (phase === 'settle' || phase === 'matchEnd' || phase === 'redeal') { els.hand.innerHTML = ''; return; }
    const n = hand.length;
    if (!n) { els.hand.innerHTML = ''; return; }
    const step = n > 1 ? Math.min(56, (750 - 24 - 96) / (n - 1)) : 0;
    const total = 96 + step * (n - 1);
    const startX = (750 - total) / 2;
    let legalIds = null;
    if (phase === 'play' && S.turn === 0) {
      legalIds = new Set(legalPlays(hand, S.trick).map((c) => c.id));
    }
    const html = hand.map((c, i) => {
      let cls = '';
      if (phase === 'bury' && S.declarer === 0) {
        if (S.selected.includes(c.id)) cls = 'lifted';
      } else if (phase === 'play' && S.turn === 0) {
        cls = legalIds.has(c.id) ? 'legal' : 'illegal';
      }
      return pcHTML(c, cls, `style="left:${(startX + i * step).toFixed(1)}px; z-index:${i + 1}"`);
    }).join('');
    els.hand.innerHTML = html;
  }

  /* =========================================================
     10. 输入绑定 / 初始化
     ========================================================= */
  function toggleMute() {
    S.muted = !S.muted;
    saveLS(CFG.storage.muted, S.muted ? '1' : '0');
    audio.setMuted(S.muted);
    document.querySelectorAll('.sound-btn').forEach((b) => {
      b.classList.toggle('muted', S.muted);
      b.setAttribute('aria-label', S.muted ? '打开声音' : '关闭声音');
    });
  }
  function bindClick(el, fn) {
    if (!el) return;
    el.addEventListener('click', () => { audio.unlock(); audio.sfx.click(); fn(); });
  }
  function openRules() { els.rules.classList.remove('hidden'); }
  function closeRules() { els.rules.classList.add('hidden'); }

  bindClick(els.btnStart, startMatch);
  bindClick(els.btnHomeRules, openRules);
  bindClick(els.btnGameRules, openRules);
  bindClick(els.btnRulesClose, closeRules);
  bindClick(els.btnHomeSound, toggleMute);
  bindClick(els.btnGameSound, toggleMute);
  bindClick(els.btnGameHome, goHome);
  bindClick(els.btnNextDeal, nextDeal);
  bindClick(els.btnAgain, startMatch);
  bindClick(els.btnBackHome, goHome);

  // 操作区按钮（事件委托）
  els.actionPanel.addEventListener('click', (e) => {
    const btn = e.target.closest('[data-act]');
    if (!btn || btn.disabled) return;
    audio.unlock();
    const act = btn.dataset.act;
    if (act === 'bid-pass') doBid(0, 0);
    else if (act === 'bid') doBid(0, Number(btn.dataset.amt));
    else if (act === 'huabo-yes') actHuabo(true);
    else if (act === 'huabo-no') actHuabo(false);
    else if (act === 'daobo-yes') actDaobo(true);
    else if (act === 'daobo-no') actDaobo(false);
    else if (act === 'trump') chooseTrump(Number(btn.dataset.suit));
    else if (act === 'bury-confirm') confirmBury();
  });

  // 手牌点击（事件委托）
  els.hand.addEventListener('click', (e) => {
    const cardEl = e.target.closest('.pc[data-cid]');
    if (!cardEl) return;
    const cid = cardEl.dataset.cid;
    audio.unlock();
    if (S.phase === 'bury' && S.declarer === 0) toggleSelect(cid);
    else if (S.phase === 'play' && S.turn === 0) playCard(0, cid);
  });

  function fitStage() {
    const vw = window.innerWidth, vh = window.innerHeight;
    const s = Math.min(vw / 750, vh / 1334);
    els.stage.style.transform = 'translate(-50%, -50%) scale(' + s + ')';
    document.body.classList.toggle('framed', vw / vh > (750 / 1334) * 1.03);
  }
  window.addEventListener('resize', fitStage);

  function init() {
    fitStage();
    els.homeBest.textContent = bestText();
    document.querySelectorAll('.sound-btn').forEach((b) => b.classList.toggle('muted', S.muted));
    // 首页扇形展示：A♠ 10♥ K♣ 5♦
    const heroCards = [mkCard(0, 14), mkCard(1, 10), mkCard(2, 13), mkCard(3, 5)];
    [1, 2, 3, 4].forEach((k, i) => { const el = $('#hc-' + k); if (el) el.innerHTML = pcHTML(heroCards[i]); });
  }
  init();

  /* =========================================================
     11. 纯 AI 对局模拟（供平衡校准与测试）
     ========================================================= */
  function simulateAIDeal(seed) {
    const rng = seed != null ? mulberry32(seed) : Math.random;
    const deck = shuffle(makeDeck(), rng);
    const hands = [[], [], [], []];
    for (let i = 0; i < 12; i++) for (let p = 0; p < 4; p++) hands[p].push(deck.pop());
    const kitty = deck.splice(0, 4);
    hands.forEach((h) => sortHand(h, null));
    const bid = { high: 0, highSeat: -1, passed: [false, false, false, false] };
    let turn = 0, guard = 0, redeal = false;
    while (guard++ < 24) {
      const next = bid.high === 0 ? CFG.startBid : bid.high + CFG.bidStep;
      const amt = aiBidAmount(hands[turn], next);
      if (amt >= next && amt <= CFG.maxBid) { bid.high = amt; bid.highSeat = turn; }
      else bid.passed[turn] = true;
      if (bid.high >= CFG.maxBid) break;
      const active = [0, 1, 2, 3].filter((p) => !bid.passed[p]);
      if (bid.highSeat >= 0 && active.length <= 1) break;
      if (bid.highSeat < 0 && active.length === 0) { redeal = true; break; }
      let t = nextSeat(turn);
      while (bid.passed[t]) t = nextSeat(t);
      turn = t;
    }
    if (redeal || bid.highSeat < 0) return { redeal: true };
    const declarer = bid.highSeat;
    const trump = aiChooseTrumpSuit(hands[declarer], bid.high);
    const defA = (declarer + 1) % 4, defB = (declarer + 3) % 4;
    const defScoreH = Math.max(defenseScore(hands[defA], null), defenseScore(hands[defB], null));
    const defScoreD = Math.max(defenseScore(hands[defA], trump), defenseScore(hands[defB], trump));
    hands[declarer] = hands[declarer].concat(kitty);
    sortHand(hands[declarer], trump);
    const buried = aiBuryCards(hands[declarer], trump);
    const buriedIds = new Set(buried.map((c) => c.id));
    hands[declarer] = hands[declarer].filter((c) => !buriedIds.has(c.id));
    let leader = declarer, tricks = 0, decPts = 0, guard2 = 0;
    while (tricks < 12 && guard2++ < 60) {
      const trick = [];
      let t = leader;
      for (let k = 0; k < 4; k++) {
        const card = aiChooseCard(hands[t], trick, t, { trump, declarer });
        if (!card) return { redeal: false, error: 'no card', tricks, handLens: hands.map((h) => h.length) };
        const i = hands[t].findIndex((c) => c.id === card.id);
        hands[t].splice(i, 1);
        trick.push({ seat: t, card });
        t = nextSeat(t);
      }
      const w = trickWinner(trick, trump);
      const pts = trick.reduce((s, x) => s + cardPoints(x.card), 0);
      if (teamOf(w) === teamOf(declarer)) decPts += pts;
      leader = w;
      tricks++;
    }
    const defPts = 100 - decPts;
    const made = decPts >= bid.high;
    return {
      redeal: false, bid: bid.high, declarer, trump, decPts, defPts, made,
      guangtou: made && defPts === 0, leftLens: hands.map((h) => h.length),
      buriedOk: buried.every((c) => cardPoints(c) === 0) && buried.length === 4,
      defScoreH, defScoreD,
    };
  }

  // 测试与调试入口
  window.__game = {
    state: S, CFG, SUITS, NAMES,
    makeDeck, cardPoints, rankName, cardLabel, sortHand, beatsCard, trickWinner, legalPlays,
    evalTrumpSuit, aiBidAmount, aiChooseTrumpSuit, aiBuryCards, aiChooseCard, simulateAIDeal,
    defenseScore, aiDecideDouble, multiplier, autoDoubled, teamMy, teamOpp,
    startMatch, startDeal, doBid, chooseTrump, actHuabo, actDaobo, goTrumpPhase, startBuryPhase, toggleSelect, confirmBury, playCard, settleDeal, nextDeal, endMatch, goHome,
    render, later,
  };
})();
