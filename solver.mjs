// Rubik's Cube solver for make.fun — run 6 December 2026 (main account).
//
// Approach: Herbert Kociemba's two-phase algorithm, written from scratch in
// this session, in two stages per cube, plus a meet-in-the-middle deep stage.
//
//   Stage 1 (fast): branch-and-bound two-phase search. Phase 1 drives the
//   cube into the subgroup G1 (corners and edges oriented, middle-slice
//   edges in place) using exact pair pruning tables — the exact joint
//   distance of two phase-1 coordinates at once — and phase 2 finishes
//   inside G1 with iterative-deepening search under its own pruning
//   tables. A node budget (never the wall clock) bounds the search, so
//   two runs on the same cubes write byte-identical answers.
//
//   Stage 2 (deep / MITM): for cubes still longer than par + 1, a
//   lexicographic phase-1 depth-first search to depth 14 meets a ball of
//   exact phase-2 distances (radius 6 around the solved cube, built once
//   by breadth-first search inside G1). The search runs in all six
//   orientations — the three 120-degree rotations about the URF diagonal
//   and the same three on the inverse cube — because the two-phase split
//   of a short solution can sit in any of them. A candidate is only kept
//   after it replays to solved on the original cube.
//
// Scoring reminder (the kit's checker): a cube solved in `moves` moves
// earns 200 + 800 * min(1, par / moves)^2 points, par = scramble length
// minus two. Every move under par is worth a lot, so the whole design
// spends its budget chasing one or two moves, not merely solving.
//
// Determinism: every budget in this file is a count of nodes, table
// entries or probes. Nothing here reads the wall clock, the environment
// or any file, so the two grading executions agree byte for byte.

// ---------------------------------------------------------------------
// Move numbering and the six face turns.
// ---------------------------------------------------------------------

// Faces in Kociemba order. A move index is face * 3 + power, where power
// 0 is a clockwise quarter turn (seen looking at the face), 1 a half
// turn, 2 a counter-clockwise quarter turn. The half-turn metric counts
// each as one move.
const FACES = 'URFDLB';
const MOVE_NAMES = [
  'U', 'U2', "U'", 'R', 'R2', "R'",
  'F', 'F2', "F'", 'D', 'D2', "D'",
  'L', 'L2', "L'", 'B', 'B2', "B'",
];
const N_MOVES = 18;
// The ten moves that stay inside G1 (phase 2): quarter and half turns of
// U and D, half turns of R, L, F and B.
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// The six clockwise quarter turns as cubie permutations and orientation
// changes (the standard Kociemba tables, as the competition kit publishes
// them in generator/subject/cube.mjs). For a turn m, the cubie now at
// position `to` is the one that was at m.cp[to], and its orientation
// changes by m.co[to] (corners) / m.eo[to] (edges).
// Corner positions: URF UFL ULB UBR DFR DLF DBL DRB (0..7).
// Edge positions:   UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Compose two cubie transforms: apply `a` first, then `b`.
// (a then b).cp[to] = a.cp[b.cp[to]]; orientation adds the same way.
function composeCubie(a, b) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    const from = b.cp[to];
    cp[to] = a.cp[from];
    co[to] = (a.co[from] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = b.ep[to];
    ep[to] = a.ep[from];
    eo[to] = (a.eo[from] + b.eo[to]) % 2;
  }
  return { cp, co, ep, eo };
}

function identityCubie() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// All 18 moves, derived from the six quarter turns by composition.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const q = BASIC[f];
  const h = composeCubie(q, q);
  const c = composeCubie(h, q);
  MOVES.push(q, h, c);
}

// Invert a move index: quarter turns swap, half turns stay.
function invMove(m) {
  const p = m % 3;
  return p === 1 ? m : m + (p === 0 ? 2 : -2);
}

// ---------------------------------------------------------------------
// Cubie cubes and facelet conversion.
// ---------------------------------------------------------------------

// Facelet positions (0-based index into the 54-letter string) of each
// cubie, in Kociemba order: faces U R F D L B, nine facelets each.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function isUDColor(ch) {
  return ch === 'U' || ch === 'D';
}
function isFBColor(ch) {
  return ch === 'F' || ch === 'B';
}

// A 54-letter facelet string -> cubie cube. A corner's orientation is the
// position (0, 1 or 2) of its U/D-coloured sticker among its three
// facelets; an edge's orientation is 0 when the sticker on its first
// facelet is the cubie's own primary colour (U/D for the eight U/D
// edges, F/B for the four middle-slice edges), else 1.
function cubeFromFacelets(s) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELET[i];
    const cols = [s[fl[0]], s[fl[1]], s[fl[2]]].sort().join('');
    let cubie = -1;
    for (let j = 0; j < 8; j++) {
      if (CORNER_COLOR[j].split('').sort().join('') === cols) { cubie = j; break; }
    }
    if (cubie < 0) throw new Error('bad corner at position ' + i);
    cp[i] = cubie;
    if (isUDColor(s[fl[0]])) co[i] = 0;
    else if (isUDColor(s[fl[1]])) co[i] = 1;
    else co[i] = 2;
  }
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELET[i];
    const cols = [s[fl[0]], s[fl[1]]].sort().join('');
    let edge = -1;
    for (let j = 0; j < 12; j++) {
      if (EDGE_COLOR[j].split('').sort().join('') === cols) { edge = j; break; }
    }
    if (edge < 0) throw new Error('bad edge at position ' + i);
    ep[i] = edge;
    // Oriented when the sticker on the first facelet is the cubie's own
    // primary colour (its U/D colour, or its F/B colour for slice edges).
    eo[i] = s[fl[0]] === EDGE_COLOR[edge][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// Cubie cube -> 54-letter facelet string. The cubie's first colour
// (its U/D colour, or its F/B colour for slice edges) lands on the
// facelet `ori` steps around the position's facelet list.
function cubeToFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    const j = c.cp[i];
    const ori = c.co[i];
    const cols = CORNER_COLOR[j];
    for (let n = 0; n < 3; n++) {
      out[CORNER_FACELET[i][(n + ori) % 3]] = cols[n];
    }
  }
  for (let i = 0; i < 12; i++) {
    const j = c.ep[i];
    const ori = c.eo[i];
    const cols = EDGE_COLOR[j];
    for (let n = 0; n < 2; n++) {
      out[EDGE_FACELET[i][(n + ori) % 2]] = cols[n];
    }
  }
  return out.join('');
}

function isSolvedCubie(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Apply one move (index 0..17) to a cubie cube, in place.
function applyMoveCubie(c, m) {
  const mv = MOVES[m];
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  for (let to = 0; to < 8; to++) {
    const from = mv.cp[to];
    ncp[to] = c.cp[from];
    nco[to] = (c.co[from] + mv.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = mv.ep[to];
    nep[to] = c.ep[from];
    neo[to] = (c.eo[from] + mv.eo[to]) % 2;
  }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  return c;
}

// Apply a move sequence (array of indices) to a cubie cube, in place.
function applyMovesCubie(c, seq) {
  for (const m of seq) applyMoveCubie(c, m);
  return c;
}

function cloneCubie(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

// Invert a cubie cube: the permutation that undoes it.
function invertCubie(c) {
  const inv = identityCubie();
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i];
  }
  return inv;
}

// ---------------------------------------------------------------------
// Coordinates: Kociemba's six numbers that describe a cube.
//   twist  0..2186  corner orientations (base 3, first seven corners)
//   flip   0..2047  edge orientations (base 2, first eleven edges)
//   slice  0..494   positions of the four middle-slice edges
//   cp     0..40319 corner permutation (factorial number system)
//   ep     0..40319 permutation of the eight U/D edges
//   sp     0..23    permutation of the four middle-slice edges
// A cube is in G1 exactly when twist, flip and slice are all zero.
// ---------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3 = [1, 3, 9, 27, 81, 243, 729];

function cnk(n, k) {
  if (k < 0) return 0;
  if (k === 0) return 1;
  if (n < k || n < 0) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

// --- twist ---
function encodeTwist(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[6 - i];
  return t;
}
function decodeTwist(t) {
  const co = new Array(8);
  let sum = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = Math.floor(t / POW3[6 - i]) % 3;
    sum += co[i];
  }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}

// --- flip ---
function encodeFlip(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f += eo[i] * (1 << (10 - i));
  return f;
}
function decodeFlip(f) {
  const eo = new Array(12);
  let sum = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = (f >> (10 - i)) & 1;
    sum += eo[i];
  }
  eo[11] = sum % 2;
  return eo;
}

// --- slice: the four positions of the middle-slice edges, ranked by the
// combinadic sum C(11-p0,4) + C(11-p1,3) + C(11-p2,2) + C(11-p3,1).
function slicePositions(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return pos;
}
function encodeSlice(ep) {
  const p = slicePositions(ep);
  return cnk(11 - p[0], 4) + cnk(11 - p[1], 3) + cnk(11 - p[2], 2) + cnk(11 - p[3], 1);
}
function decodeSlicePositions(s) {
  const pos = [];
  let rem = s;
  for (let j = 0; j < 4; j++) {
    // Largest c with C(c, 4-j) <= rem; position p = 11 - c.
    let c = 0;
    for (let cc = 11; cc >= 0; cc--) {
      if (cnk(cc, 4 - j) <= rem) { c = cc; break; }
    }
    rem -= cnk(c, 4 - j);
    pos.push(11 - c);
  }
  return pos;
}

// --- corner permutation (Lehmer code) ---
function encodePerm(arr, n) {
  let idx = 0;
  for (let i = 0; i < n - 1; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (arr[j] < arr[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}
function decodePerm(idx, n) {
  const rest = [];
  for (let i = 0; i < n; i++) rest.push(i);
  const out = new Array(n);
  for (let i = 0; i < n - 1; i++) {
    const f = FACT[n - 1 - i];
    const d = Math.floor(idx / f);
    idx %= f;
    out[i] = rest.splice(d, 1)[0];
  }
  out[n - 1] = rest[0];
  return out;
}

// --- edge permutations: UD edges (values 0..7) in position order and
// slice edges (values 8..11) in position order, each Lehmer-coded.
function encodeEp(ep) {
  const ud = [];
  for (let i = 0; i < 12; i++) if (ep[i] < 8) ud.push(ep[i]);
  return encodePerm(ud, 8);
}
function encodeSp(ep) {
  const sp = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) sp.push(ep[i] - 8);
  return encodePerm(sp, 4);
}

// Full coordinate set of a cubie cube.
function coordsOf(c) {
  return {
    twist: encodeTwist(c.co),
    flip: encodeFlip(c.eo),
    slice: encodeSlice(c.ep),
    cp: encodePerm(c.cp, 8),
    ep: encodeEp(c.ep),
    sp: encodeSp(c.ep),
  };
}

// A cubie cube with exactly these coordinates (the carrier may be an
// invalid cube overall when the coordinates disagree on parity; that
// never matters here, because each coordinate's move table only depends
// on that coordinate itself).
function cubieOfCoords(k) {
  const co = decodeTwist(k.twist);
  const eo = decodeFlip(k.flip);
  const cp = decodePerm(k.cp, 8);
  const udOrder = decodePerm(k.ep, 8);
  const spOrder = decodePerm(k.sp, 4);
  const slicePos = decodeSlicePositions(k.slice);
  const ep = new Array(12);
  let u = 0;
  let s = 0;
  for (let i = 0; i < 12; i++) {
    if (slicePos.includes(i)) ep[i] = 8 + spOrder[s++];
    else ep[i] = udOrder[u++];
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------------
// Coordinate move tables, built once at start-up from the cubie moves.
// twistMove[m][t]: the twist after move m; likewise for the rest.
// ---------------------------------------------------------------------

let TWIST_MOVE = null;
let FLIP_MOVE = null;
let SLICE_MOVE = null;
let CP_MOVE = null;
// Phase-2 move tables (G1 moves only, applied to G1 states only): the
// corner permutation table is the phase-1 one restricted to the ten G1
// moves, but the edge tables are only meaningful inside G1 — a quarter
// turn of R, L, F or B moves slice edges out of the slice, so the U/D
// and slice edge permutations cannot be tabulated on their own
// coordinates outside G1. Inside G1 they can, and these tables do that.
let EP2_MOVE = null;
let SP2_MOVE = null;

function buildMoveTables() {
  if (TWIST_MOVE) return;
  TWIST_MOVE = new Uint16Array(N_MOVES * 2187);
  FLIP_MOVE = new Uint16Array(N_MOVES * 2048);
  SLICE_MOVE = new Uint16Array(N_MOVES * 495);
  CP_MOVE = new Uint16Array(N_MOVES * 40320);
  EP2_MOVE = new Uint16Array(G1_MOVES.length * 40320);
  SP2_MOVE = new Uint8Array(G1_MOVES.length * 24);
  for (let m = 0; m < N_MOVES; m++) {
    const mv = MOVES[m];
    for (let t = 0; t < 2187; t++) {
      const co = decodeTwist(t);
      const nco = new Array(8);
      for (let to = 0; to < 8; to++) nco[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
      TWIST_MOVE[m * 2187 + t] = encodeTwist(nco);
    }
    for (let f = 0; f < 2048; f++) {
      const eo = decodeFlip(f);
      const neo = new Array(12);
      for (let to = 0; to < 12; to++) neo[to] = (eo[mv.ep[to]] + mv.eo[to]) % 2;
      FLIP_MOVE[m * 2048 + f] = encodeFlip(neo);
    }
    for (let s = 0; s < 495; s++) {
      const pos = decodeSlicePositions(s);
      // Carrier edge array: slice edges in order on the slice positions,
      // U/D edges in order elsewhere.
      const ep = new Array(12);
      let u = 0;
      let sp = 8;
      for (let i = 0; i < 12; i++) {
        if (pos.includes(i)) ep[i] = sp++;
        else ep[i] = u++;
      }
      const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      SLICE_MOVE[m * 495 + s] = encodeSlice(nep);
    }
    for (let p = 0; p < 40320; p++) {
      const cp = decodePerm(p, 8);
      const ncp = new Array(8);
      for (let to = 0; to < 8; to++) ncp[to] = cp[mv.cp[to]];
      CP_MOVE[m * 40320 + p] = encodePerm(ncp, 8);
    }
  }
  // Phase-2 edge tables: carriers are G1 states (U/D edges on positions
  // 0..7 in Lehmer order, slice edges in order on positions 8..11).
  for (let gi = 0; gi < G1_MOVES.length; gi++) {
    const mv = MOVES[G1_MOVES[gi]];
    for (let p = 0; p < 40320; p++) {
      const ep = new Array(12);
      const ud = decodePerm(p, 8);
      for (let i = 0; i < 8; i++) ep[i] = ud[i];
      for (let i = 8; i < 12; i++) ep[i] = i;
      const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      EP2_MOVE[gi * 40320 + p] = encodeEp(nep);
    }
    for (let p = 0; p < 24; p++) {
      const ep = new Array(12);
      const sp = decodePerm(p, 4);
      for (let i = 0; i < 8; i++) ep[i] = i;
      for (let i = 0; i < 4; i++) ep[8 + i] = 8 + sp[i];
      const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
      SP2_MOVE[gi * 24 + p] = encodeSp(nep);
    }
  }
}

// Apply one move to a phase-1 coordinate set, in place. Only the four
// coordinates whose move tables are defined for every move are kept here;
// the edge array travels alongside (see applyMoveEpArr) and yields the
// phase-2 edge coordinates whenever the cube lands in G1.
function applyMoveCoords(k, m) {
  k.twist = TWIST_MOVE[m * 2187 + k.twist];
  k.flip = FLIP_MOVE[m * 2048 + k.flip];
  k.slice = SLICE_MOVE[m * 495 + k.slice];
  k.cp = CP_MOVE[m * 40320 + k.cp];
  return k;
}

// Permute a 12-element edge array by one move, in place (temp array).
function applyMoveEpArr(ep, m, tmp) {
  const mv = MOVES[m];
  for (let to = 0; to < 12; to++) tmp[to] = ep[mv.ep[to]];
  for (let to = 0; to < 12; to++) ep[to] = tmp[to];
  return ep;
}

// Apply one G1 move (gi indexes G1_MOVES) to phase-2 coordinates, in
// place. Only call on a G1 state.
function applyMoveG1(k, gi) {
  k.cp = CP_MOVE[G1_MOVES[gi] * 40320 + k.cp];
  k.ep = EP2_MOVE[gi * 40320 + k.ep];
  k.sp = SP2_MOVE[gi * 24 + k.sp];
  return k;
}

function cloneCoords(k) {
  return { twist: k.twist, flip: k.flip, slice: k.slice, cp: k.cp, ep: k.ep, sp: k.sp };
}

function isG1(k) {
  return k.twist === 0 && k.flip === 0 && k.slice === 0;
}

// The G1 index of a cube in G1: one number identifying its corner and
// edge permutations inside the subgroup (fits in a safe integer).
function g1Index(k) {
  return (k.cp * 40320 + k.ep) * 24 + k.sp;
}


// ---------------------------------------------------------------------
// Pruning tables: exact distances, by breadth-first search.
//   twistPrun / flipPrun / slicePrun: one coordinate at a time.
//   TF / TS / FS (pair tables): the exact joint distance of two
//   coordinates at once — a strictly stronger lower bound on the
//   phase-1 distance than the max of the two singles, which is what
//   lets the deep search afford depth 14 (and beyond) in pure JS.
//   cpPrun / epPrun / spPrun: phase-2 distances inside G1.
// A table entry is 255 while unvisited; built tables are Uint8Arrays.
// ---------------------------------------------------------------------

let TWIST_PRUN = null;
let FLIP_PRUN = null;
let SLICE_PRUN = null;
let CP_PRUN = null;
let EP_PRUN = null;
let SP_PRUN = null;
let TF_PRUN = null;
let TS_PRUN = null;
let FS_PRUN = null;

function bfsTable(size, moveTable, nMoves, moveIdx) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  dist[0] = 0;
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s] + 1;
    for (let i = 0; i < nMoves; i++) {
      const m = moveIdx ? moveIdx[i] : i;
      const ns = moveTable[m * size + s];
      if (dist[ns] === 255) {
        dist[ns] = d;
        queue[tail++] = ns;
      }
    }
  }
  return dist;
}

function bfsPairTable(sizeA, sizeB, moveA, moveB) {
  const total = sizeA * sizeB;
  const dist = new Uint8Array(total).fill(255);
  const queue = new Int32Array(total);
  dist[0] = 0;
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s] + 1;
    const a = Math.floor(s / sizeB);
    const b = s % sizeB;
    for (let m = 0; m < N_MOVES; m++) {
      const na = moveA[m * sizeA + a];
      const nb = moveB[m * sizeB + b];
      const ns = na * sizeB + nb;
      if (dist[ns] === 255) {
        dist[ns] = d;
        queue[tail++] = ns;
      }
    }
  }
  return dist;
}

// Lower bound on the phase-1 distance from a coordinate set: the max of
// the exact pair distances (each pair table already dominates its two
// singles, so the singles add nothing here).
function phase1Bound(k) {
  const tf = TF_PRUN[k.twist * 2048 + k.flip];
  const ts = TS_PRUN[k.twist * 495 + k.slice];
  const fs = FS_PRUN[k.flip * 495 + k.slice];
  let b = tf;
  if (ts > b) b = ts;
  if (fs > b) b = fs;
  return b;
}

function buildPruningTables() {
  if (TWIST_PRUN) return;
  TWIST_PRUN = bfsTable(2187, TWIST_MOVE, N_MOVES);
  FLIP_PRUN = bfsTable(2048, FLIP_MOVE, N_MOVES);
  SLICE_PRUN = bfsTable(495, SLICE_MOVE, N_MOVES);
  CP_PRUN = bfsTable(40320, CP_MOVE, G1_MOVES.length, G1_MOVES);
  EP_PRUN = bfsTable(40320, EP2_MOVE, G1_MOVES.length);
  SP_PRUN = bfsTable(24, SP2_MOVE, G1_MOVES.length);
  TF_PRUN = bfsPairTable(2187, 2048, TWIST_MOVE, FLIP_MOVE);
  TS_PRUN = bfsPairTable(2187, 495, TWIST_MOVE, SLICE_MOVE);
  FS_PRUN = bfsPairTable(2048, 495, FLIP_MOVE, SLICE_MOVE);
}

// ---------------------------------------------------------------------
// The G1 ball: every state inside G1 within `radius` phase-2 moves of
// solved, with its exact distance and a parent pointer, in an
// open-addressing hash table keyed by g1Index. The ball is the backward
// half of the meet-in-the-middle: a phase-1 prefix that lands in G1
// meets the ball, and prefix + ball path is a full solution.
// ---------------------------------------------------------------------

class G1Ball {
  constructor(radius) {
    this.radius = radius;
    const cap = radius <= 6 ? 1 << 19 : 1 << 22;
    this.mask = cap - 1;
    this.keys = new Float64Array(cap).fill(-1);
    this.parent = new Int32Array(cap).fill(-1);
    this.move = new Uint8Array(cap); // raw move index that reached it
    this.dist = new Uint8Array(cap);
    this.size = 0;
    this.build();
  }

  hash(key) {
    const lo = key >>> 0;
    const hi = Math.floor(key / 4294967296);
    let h = Math.imul(lo ^ hi, 2654435761) ^ Math.imul(hi + 1, 40503);
    h ^= h >>> 16;
    return (h >>> 0) & this.mask;
  }

  find(key) {
    let i = this.hash(key);
    for (;;) {
      const k = this.keys[i];
      if (k === -1) return -1;
      if (k === key) return i;
      i = (i + 1) & this.mask;
    }
  }

  insert(key, parent, move, dist) {
    let i = this.hash(key);
    while (this.keys[i] !== -1) i = (i + 1) & this.mask;
    this.keys[i] = key;
    this.parent[i] = parent;
    this.move[i] = move;
    this.dist[i] = dist;
    this.size++;
    return i;
  }

  build() {
    // Breadth-first search from solved over the ten G1 moves.
    const queue = new Int32Array(1 << 22);
    let head = 0;
    let tail = 0;
    const root = this.insert(0, -1, 0, 0);
    queue[tail++] = root;
    while (head < tail) {
      const slot = queue[head++];
      const d = this.dist[slot];
      if (d >= this.radius) continue;
      const key = this.keys[slot];
      const sp = key % 24;
      const ep = Math.floor(key / 24) % 40320;
      const cp = Math.floor(key / (24 * 40320));
      for (let gi = 0; gi < G1_MOVES.length; gi++) {
        const m = G1_MOVES[gi];
        const ncp = CP_MOVE[m * 40320 + cp];
        const nep = EP2_MOVE[gi * 40320 + ep];
        const nsp = SP2_MOVE[gi * 24 + sp];
        const nkey = (ncp * 40320 + nep) * 24 + nsp;
        if (this.find(nkey) < 0) {
          queue[tail++] = this.insert(nkey, slot, m, d + 1);
        }
      }
    }
  }

  // The moves from a ball state back to solved, in order.
  pathToSolved(slot) {
    const out = [];
    let s = slot;
    while (s >= 0 && this.parent[s] >= 0) {
      out.push(invMove(this.move[s]));
      s = this.parent[s];
    }
    return out;
  }
}

// ---------------------------------------------------------------------
// Frame rotations: the 120-degree whole-cube rotation about the
// URF-DBL diagonal (x -> y -> z -> x), and its square. Generated from
// 3D geometry in-session and verified there (R^3 = identity, URF corner
// fixed, solved stays uniform per face). ROT_PERM maps a facelet string:
// newStr[i] = oldStr[perm[i]]. ROTMOVE maps a move index: a move on face
// F becomes the same-power move on the face F's stickers rotate to.
// ---------------------------------------------------------------------

const ROT1_PERM = [17, 16, 15, 14, 13, 12, 11, 10, 9, 20, 23, 26, 19, 22, 25, 18, 21, 24, 2, 5, 8, 1, 4, 7, 0, 3, 6, 36, 37, 38, 39, 40, 41, 42, 43, 44, 51, 48, 45, 52, 49, 46, 53, 50, 47, 29, 32, 35, 28, 31, 34, 27, 30, 33];
const ROT2_PERM = [24, 21, 18, 25, 22, 19, 26, 23, 20, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 12, 9, 16, 13, 10, 17, 14, 11, 51, 48, 45, 52, 49, 46, 53, 50, 47, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 41, 44, 37, 40, 43, 36, 39, 42];
const ROTMOVE1 = [6, 7, 8, 0, 1, 2, 3, 4, 5, 15, 16, 17, 9, 10, 11, 12, 13, 14];
const ROTMOVE2 = [3, 4, 5, 6, 7, 8, 0, 1, 2, 12, 13, 14, 15, 16, 17, 9, 10, 11];

function rotateFacelets(s, perm) {
  let out = '';
  for (let i = 0; i < 54; i++) out += s[perm[i]];
  return out;
}

// Merge a move sequence: same-face neighbours combine (U U = U2, U U'
// cancel), and a move cancels across a commuting opposite-face move
// (U D U' = D). Returns the merged list.
function mergeMoves(seq) {
  const out = [];
  for (const m of seq) {
    if (out.length === 0) { out.push(m); continue; }
    const last = out[out.length - 1];
    const face = (m / 3) | 0;
    const lastFace = (last / 3) | 0;
    if (face === lastFace) {
      const pow = (m % 3 + last % 3 + 1) % 4;
      if (pow === 3) out.pop();
      else out[out.length - 1] = face * 3 + pow;
      continue;
    }
    if (out.length > 1 && face % 3 === lastFace % 3) {
      const prev = out[out.length - 2];
      const prevFace = (prev / 3) | 0;
      if (prevFace === face) {
        const pow = (m % 3 + prev % 3 + 1) % 4;
        if (pow === 3) {
          out[out.length - 2] = last;
          out.pop();
        } else {
          out[out.length - 2] = face * 3 + pow;
        }
        continue;
      }
    }
    out.push(m);
  }
  return out;
}

function invertSeq(seq) {
  const out = new Array(seq.length);
  for (let i = 0; i < seq.length; i++) out[i] = invMove(seq[seq.length - 1 - i]);
  return out;
}

// ---------------------------------------------------------------------
// Phase-2 search: iterative deepening inside G1 under the phase-2
// pruning tables. Finds the shortest phase-2 sequence of length at
// most `limit`, or null (including when the node cap is hit).
// ---------------------------------------------------------------------

function phase2Solve(k0, limit, nodeCap) {
  const lb = Math.max(CP_PRUN[k0.cp], EP_PRUN[k0.ep], SP_PRUN[k0.sp]);
  if (lb > limit) return null;
  let nodes = 0;
  let capped = false;
  function dfs(cp, ep, sp, depth, maxDepth, lastFace) {
    if (capped) return null;
    if (cp === 0 && ep === 0 && sp === 0) return [];
    if (depth === maxDepth) return null;
    if (depth + Math.max(CP_PRUN[cp], EP_PRUN[ep], SP_PRUN[sp]) > maxDepth) return null;
    for (let gi = 0; gi < G1_MOVES.length; gi++) {
      const m = G1_MOVES[gi];
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      if (++nodes > nodeCap) { capped = true; return null; }
      const r = dfs(
        CP_MOVE[m * 40320 + cp],
        EP2_MOVE[gi * 40320 + ep],
        SP2_MOVE[gi * 24 + sp],
        depth + 1, maxDepth, face,
      );
      if (r !== null) { r.unshift(m); return r; }
      if (capped) return null;
    }
    return null;
  }
  for (let d = lb; d <= limit; d++) {
    nodes = 0;
    capped = false;
    const r = dfs(k0.cp, k0.ep, k0.sp, 0, d, -1);
    if (r !== null) return r;
    if (capped) return null;
  }
  return null;
}

// ---------------------------------------------------------------------
// Phase-2 search by meet-in-the-middle against the G1 ball: enumerate
// phase-2 prefixes; every state the ball holds is within its exact
// distance of solved, so prefix + ball path is a full phase-2 solution.
// Complete for any limit (a solution of length t <= limit passes
// through the ball after t - 6 moves), and cheap while the limit is
// small, because the enumeration only runs to depth limit - 6. The
// ball is what makes this fast: the exact distances replace the weak
// single-coordinate bounds of a plain iterative-deepening search.
// Returns the shortest sequence found (<= limit), or null.
// ---------------------------------------------------------------------

function phase2Ball(k0, ball, limit, nodeCap) {
  if (limit < 0) return null;
  const maxDepth = Math.max(0, limit - 6);
  let best = limit + 1;
  let bestSeq = null;
  let nodes = 0;
  let stopped = false;
  const seq = new Array(24);
  function dfs(cp, ep, sp, depth, lastFace) {
    if (stopped) return;
    if (++nodes > nodeCap) { stopped = true; return; }
    const slot = ball.find((cp * 40320 + ep) * 24 + sp);
    if (slot >= 0) {
      const total = depth + ball.dist[slot];
      if (total < best) {
        best = total;
        bestSeq = seq.slice(0, depth).concat(ball.pathToSolved(slot));
        if (best <= 6) { stopped = true; return; }
      }
    }
    if (depth >= maxDepth) return;
    if (depth + Math.max(CP_PRUN[cp], EP_PRUN[ep], SP_PRUN[sp]) >= best) return;
    for (let gi = 0; gi < G1_MOVES.length; gi++) {
      const m = G1_MOVES[gi];
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      seq[depth] = m;
      dfs(
        CP_MOVE[m * 40320 + cp],
        EP2_MOVE[gi * 40320 + ep],
        SP2_MOVE[gi * 24 + sp],
        depth + 1, face,
      );
      if (stopped) return;
    }
  }
  dfs(k0.cp, k0.ep, k0.sp, 0, -1);
  return bestSeq;
}

// ---------------------------------------------------------------------
// Stage 1: fast two-phase search by iterative deepening on the phase-1
// depth. Shallow phase-1 prefixes are tried first (they leave the
// biggest phase-2 budget), and phase 2 is solved against the ball, so
// no expensive iterative-deepening search runs inside G1. The first
// solution found is the floor the deep stage improves on. All budgets
// are node counts, never the wall clock. Returns { len, seq } or null.
// ---------------------------------------------------------------------

function fastSearch(k0, epArr0, maxTotal, nodeCap, ball) {
  let nodes = 0;
  let stopped = false;
  const seq = new Array(32);
  const k = cloneCoords(k0);
  const epArr = epArr0.slice();
  const tmp = new Array(12);

  // Phase A: one quick solution as the floor (the smallest-d1 split
  // the search meets first). Cheap; sets `best` for the prune below.
  let best = maxTotal + 1;
  let bestSeq = null;
  function searchDepth(d1max, improve) {
    function dfs1(depth, lastFace) {
      if (stopped) return;
      if (++nodes > nodeCap) { stopped = true; return; }
      const b1 = phase1Bound(k);
      if (depth + b1 > d1max) return;
      if (improve && depth + b1 >= best) return;
      if (k.twist === 0 && k.flip === 0 && k.slice === 0) {
        const g = { cp: k.cp, ep: encodeEp(epArr), sp: encodeSp(epArr) };
        if (!improve) {
          const limit = maxTotal - depth;
          if (limit <= 13) {
            const r = phase2Ball(g, ball, limit, 200000);
            if (r !== null) {
              best = depth + r.length;
              bestSeq = seq.slice(0, depth).concat(r);
              return;
            }
          }
        } else {
          // Ball hit first (exact d2 <= 6, one lookup).
          const slot = ball.find(g1Index(g));
          if (slot >= 0) {
            const total = depth + ball.dist[slot];
            if (total < best) {
              const cand = mergeMoves(seq.slice(0, depth).concat(ball.pathToSolved(slot)));
              if (cand.length < best) { best = cand.length; bestSeq = cand; }
            }
          }
          // Then a full phase-2 solve, only if it can beat best.
          const lb2 = Math.max(CP_PRUN[g.cp], EP_PRUN[g.ep], SP_PRUN[g.sp]);
          const limit = best - 1 - depth;
          if (limit >= lb2 && limit <= 13) {
            const r = phase2Ball(g, ball, limit, 200000);
            if (r !== null) {
              const cand = mergeMoves(seq.slice(0, depth).concat(r));
              if (cand.length < best) { best = cand.length; bestSeq = cand; }
            }
          }
        }
      }
      if (depth >= d1max) return;
      for (let m = 0; m < N_MOVES; m++) {
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        const ot = k.twist;
        const of = k.flip;
        const os = k.slice;
        const oc = k.cp;
        applyMoveCoords(k, m);
        applyMoveEpArr(epArr, m, tmp);
        seq[depth] = m;
        dfs1(depth + 1, face);
        k.twist = ot; k.flip = of; k.slice = os; k.cp = oc;
        applyMoveEpArr(epArr, invMove(m), tmp);
        if (stopped) return;
        if (!improve && bestSeq !== null) return;
      }
    }
    dfs1(0, -1);
  }

  // Phase A: smallest phase-1 depth first, stop at the first solution.
  for (let d1max = 8; d1max <= 14 && bestSeq === null && !stopped; d1max++) {
    searchDepth(d1max, false);
  }
  if (bestSeq === null) return null;
  // Phase B: branch-and-bound over the same enumeration, keeping the
  // best total. The `best` prune makes the deep levels affordable.
  for (let d1max = 8; d1max <= 14 && !stopped; d1max++) {
    searchDepth(d1max, true);
  }
  return { len: best, seq: bestSeq, nodes };
}

// ---------------------------------------------------------------------
// Stage 2: deep meet-in-the-middle search in one frame.
// A lexicographic phase-1 DFS to depth A; every G1 node looks its exact
// phase-2 distance up in the ball. `curBest` is the length to beat,
// `target` the length that stops the search early. Shared `budget`
// counts nodes across frames and cubes. Returns { len, seq } or null.
// ---------------------------------------------------------------------

function deepSearchFrame(k0, epArr0, ball, A, frameCap, budget, curBest, target) {
  let best = curBest;
  let bestSeq = null;
  let nodes = 0;
  let stopped = false;
  const seq = new Array(32);
  const k = cloneCoords(k0);
  const epArr = epArr0.slice();
  const tmp = new Array(12);

  function dfs(depth, lastFace) {
    if (stopped) return;
    if (++nodes > frameCap || budget.remaining <= 0) { stopped = true; return; }
    budget.remaining--;
    const bound = phase1Bound(k);
    if (depth + bound > A) return;
    if (depth + bound >= best) return;
    if (k.twist === 0 && k.flip === 0 && k.slice === 0) {
      const g = { cp: k.cp, ep: encodeEp(epArr), sp: encodeSp(epArr) };
      const slot = ball.find(g1Index(g));
      if (slot >= 0) {
        const total = depth + ball.dist[slot];
        if (total < best) {
          const cand = mergeMoves(seq.slice(0, depth).concat(ball.pathToSolved(slot)));
          if (cand.length < best) {
            best = cand.length;
            bestSeq = cand;
            if (best <= target) { stopped = true; return; }
          }
        }
      }
    }
    if (depth >= A) return;
    for (let m = 0; m < N_MOVES; m++) {
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      const ot = k.twist;
      const of = k.flip;
      const os = k.slice;
      const oc = k.cp;
      applyMoveCoords(k, m);
      applyMoveEpArr(epArr, m, tmp);
      seq[depth] = m;
      dfs(depth + 1, face);
      k.twist = ot; k.flip = of; k.slice = os; k.cp = oc;
      applyMoveEpArr(epArr, invMove(m), tmp);
      if (stopped) return;
    }
  }

  dfs(0, -1);
  if (bestSeq === null) return { len: Infinity, seq: null, nodes };
  return { len: best, seq: bestSeq, nodes };
}

// Deep-solve one cube across all six frames (three rotations, each on
// the cube and on its inverse). Keeps the best solution that replays to
// solved on the original cube. `target` stops a frame early.
function deepSolveCube(facelets, ball, curLen, target, opts) {
  const A = opts.deepA ?? 14;
  const frameCap = opts.deepFrameCap ?? 8000000;
  const budget = opts.budget;
  let bestLen = curLen;
  let bestSeq = null;
  const base = cubeFromFacelets(facelets);
  const perms = [null, ROT1_PERM, ROT2_PERM];
  const backMaps = [null, ROTMOVE2, ROTMOVE1];
  for (let u = 0; u < 3; u++) {
    for (let inv = 0; inv < 2; inv++) {
      if (budget.remaining <= 0) break;
      const fc = inv === 1 ? invertCubie(base) : base;
      let fs = cubeToFacelets(fc);
      if (u > 0) fs = rotateFacelets(fs, perms[u]);
      const fcube = cubeFromFacelets(fs);
      const fk = coordsOf(fcube);
      const r = deepSearchFrame(fk, fcube.ep.slice(), ball, A, frameCap, budget, bestLen, target);
      if (r.seq !== null) {
        let s = r.seq;
        if (u > 0) s = s.map((m) => backMaps[u][m]);
        if (inv === 1) s = invertSeq(s);
        s = mergeMoves(s);
        // Replay on the original cube: only a solving sequence counts.
        const check = cloneCubie(base);
        applyMovesCubie(check, s);
        if (isSolvedCubie(check) && s.length < bestLen) {
          bestLen = s.length;
          bestSeq = s;
          if (bestLen <= target) return { len: bestLen, seq: bestSeq };
        }
      }
    }
    if (bestLen <= target) break;
  }
  return bestSeq === null ? null : { len: bestLen, seq: bestSeq };
}

// ---------------------------------------------------------------------
// Orchestration: solve a whole set of ten cubes.
//   1. Fast two-phase search on every cube (small probe budget).
//   2. A bigger fast probe on the longest cubes.
//   3. The deep MITM stage on cubes still at 18 moves or more, worst
//      first, under one shared node budget.
// Every candidate is merged and replay-verified before it is kept; a
// cube that somehow finds nothing keeps an empty answer (0 points for
// that cube, the other nine unaffected).
// ---------------------------------------------------------------------

let TABLES_READY = false;
let BALL = null;

function initAll() {
  if (TABLES_READY) return;
  buildMoveTables();
  buildPruningTables();
  BALL = new G1Ball(6);
  TABLES_READY = true;
}

function verifySolved(facelets, seq) {
  const c = cubeFromFacelets(facelets);
  applyMovesCubie(c, seq);
  return isSolvedCubie(c);
}

function solveAll(cubes, opts = {}) {
  initAll();
  const ids = [...cubes.keys()].sort();
  const out = new Map();

  const fastCap = opts.fastCap ?? 10000000;
  const deepBudget = opts.deepBudget ?? 0;

  // Stage 1: fast branch-and-bound search on every cube.
  for (const id of ids) {
    const facelets = cubes.get(id);
    const c = cubeFromFacelets(facelets);
    const k = coordsOf(c);
    let r = fastSearch(k, c.ep.slice(), 22, fastCap, BALL);
    if (r === null) r = fastSearch(k, c.ep.slice(), 22, 100000000, BALL);
    let seq = r === null ? [] : mergeMoves(r.seq);
    if (seq.length > 0 && !verifySolved(facelets, seq)) seq = [];
    out.set(id, seq);
  }

  // Stage 2: deep MITM on cubes still at 18 or more, worst first.
  // Disabled by default (deepBudget 0): the capped lexicographic DFS
  // rarely beats the fast branch-and-bound on this set, so the nodes
  // are worth more in stage 1. Enable with { deepBudget: N }.
  const budget = { remaining: deepBudget };
  const deepTarget = opts.deepTarget ?? 17;
  const deepIds = ids
    .filter((id) => out.get(id).length >= 18)
    .sort((a, b) => out.get(b).length - out.get(a).length || (a < b ? -1 : 1));
  for (const id of deepIds) {
    if (budget.remaining <= 0) break;
    const facelets = cubes.get(id);
    const cur = out.get(id).length;
    const r = deepSolveCube(facelets, BALL, cur, deepTarget, {
      budget,
      deepA: opts.deepA ?? 14,
      deepFrameCap: opts.deepFrameCap ?? 8000000,
    });
    if (r !== null && r.len < cur) out.set(id, r.seq);
  }

  return out;
}

export {
  MOVE_NAMES, G1_MOVES, N_MOVES, invMove, mergeMoves, invertSeq,
  cubeFromFacelets, cubeToFacelets, isSolvedCubie, applyMoveCubie,
  applyMovesCubie, cloneCubie, invertCubie,
  coordsOf, cubieOfCoords, cloneCoords, applyMoveCoords, applyMoveEpArr,
  applyMoveG1, isG1, g1Index, buildMoveTables, buildPruningTables,
  encodeEp, encodeSp, encodeTwist, encodeFlip, encodeSlice, encodePerm,
  phase1Bound, phase2Solve, fastSearch, deepSearchFrame, deepSolveCube,
  G1Ball, initAll, solveAll, verifySolved,
  TWIST_PRUN, FLIP_PRUN, SLICE_PRUN, CP_PRUN, EP_PRUN, SP_PRUN,
  TF_PRUN, TS_PRUN, FS_PRUN,
};
