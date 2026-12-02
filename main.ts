// Nonogram solver — exact line analysis, queue propagation, root probing and
// depth-first search over whole-line placements.
//
// A cell is 0 unknown, 1 filled, 2 empty. The solver is deterministic by
// construction: it never reads the clock, the environment, or any randomness.
// Every budget is a count of work performed (line analyses, search nodes), so
// two runs on the same set write the same bytes.
//
// How a puzzle is solved, in order:
//   1. Line analysis: for one row or column, a forward/backward dynamic
//      program over its clue's blocks weighs every placement consistent with
//      the cells already known; a cell every placement agrees on is forced.
//   2. Propagation: lines are kept in a work queue. Solving a line that sets
//      new cells enqueues the perpendicular lines through those cells, until
//      the queue drains and the grid sits at a fixed point.
//   3. Probing: at the root, every unknown cell is tried both ways (most
//      constrained cells first). A value that contradicts is ruled out; cells
//      both trials agree on are kept. Bounded by a work budget.
//   4. Search: branch on the line with the fewest consistent placements and
//      try each placement in turn, propagating after each. A line with very
//      many placements is branched on by single cell instead. The first fully
//      consistent grid wins; any grid satisfying every clue scores, so the
//      search stops at the first one.
//   5. If a puzzle's work budget runs out, the best partial grid is written
//      out (unknown cells as empty), still in the stated format, so the
//      instance is answered even when it is not solved.
//
// Input:  /input/<id>/puzzle.txt — "<width> <height>", then one clue line per
// row, then one per column; a blank clue line means no blocks.
// Output: /output/<id>/solution.txt — one line per row of '#' and '.'.
// Env overrides MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR exist for local runs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// One line, analysed exactly
// ---------------------------------------------------------------------------

// Scratch tables reused by every line analysis (the analyser is never
// re-entered, so sharing is safe). They grow to the largest line seen.
const scratch = {
  fwd: new Uint8Array(0),
  bwd: new Uint8Array(0),
  filledBefore: new Int32Array(0),
  emptyBefore: new Int32Array(0),
  canEmpty: new Uint8Array(0),
  cover: new Int32Array(0),
};

// analyseLine(cells, clue, forced) — cells is one row or column (values
// UNKNOWN/FILLED/EMPTY), clue is its block lengths. Writes into `forced` the
// value every placement consistent with the known cells agrees on (UNKNOWN
// where placements disagree) and returns true; returns false when no
// placement fits the known cells at all.
//
// Two tables over "first j blocks":
//   fwd[j][i] — blocks 0..j-1 fit inside cells [0, i)
//   bwd[j][i] — blocks j..k-1 fit inside cells [i, L)
// A cell can be empty when some split of the blocks leaves it uncovered, and
// can be filled when some block can cover it with both sides fitting.
function analyseLine(cells, clue, forced) {
  const L = cells.length;
  const k = clue.length;
  const W = L + 1;
  const need = (k + 1) * W;
  if (scratch.fwd.length < need) {
    scratch.fwd = new Uint8Array(need);
    scratch.bwd = new Uint8Array(need);
  }
  if (scratch.filledBefore.length < W) {
    scratch.filledBefore = new Int32Array(W);
    scratch.emptyBefore = new Int32Array(W);
    scratch.canEmpty = new Uint8Array(L);
    scratch.cover = new Int32Array(W);
  }
  const fwd = scratch.fwd;
  const bwd = scratch.bwd;
  const filledBefore = scratch.filledBefore;
  const emptyBefore = scratch.emptyBefore;
  const canEmpty = scratch.canEmpty;
  const cover = scratch.cover;
  fwd.fill(0, 0, need);
  bwd.fill(0, 0, need);
  canEmpty.fill(0, 0, L);
  cover.fill(0, 0, W);

  // Prefix counts, so "is there a known filled/empty cell in [a, b)" is a
  // constant-time subtraction.
  for (let i = 0; i < L; i++) {
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const hasFilled = (a, b) => filledBefore[b] - filledBefore[a] > 0;
  const hasEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] > 0;

  // Forward: fwd[j * W + i] says the first j blocks fit in [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = hasFilled(0, i) ? 0 : 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      // Cell i-1 stays empty; the first j blocks already fit in [0, i-1).
      if (cells[i - 1] !== FILLED && fwd[base + i - 1]) ok = 1;
      // Or block j-1 ends exactly at i: it spans [i-len, i).
      const s = i - len;
      if (!ok && s >= 0 && !hasEmpty(s, i)) {
        if (j === 1) {
          if (fwd[s]) ok = 1;
        } else if (s >= 1 && cells[s - 1] !== FILLED && fwd[prev + s - 1]) {
          ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * W + L]) return false;

  // Backward: bwd[j * W + i] says blocks j..k-1 fit in [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W + i] = hasFilled(i, L) ? 0 : 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      // Cell i stays empty; blocks j..k-1 fit in [i+1, L).
      if (cells[i] !== FILLED && bwd[base + i + 1]) ok = 1;
      // Or block j starts exactly at i: it spans [i, i+len).
      const e = i + len;
      if (!ok && e <= L && !hasEmpty(i, e)) {
        if (j === k - 1) {
          if (bwd[k * W + e]) ok = 1;
        } else if (e < L && cells[e] !== FILLED && bwd[next + e + 1]) {
          ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }

  // A cell can be empty when some split of the blocks leaves it uncovered:
  // the first j blocks fit before it and the rest fit after it.
  for (let c = 0; c < L; c++) {
    if (cells[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] && bwd[j * W + c + 1]) {
        canEmpty[c] = 1;
        break;
      }
    }
  }

  // A cell can be filled when some block can cover it with both sides
  // fitting. `cover` is a difference array over the cells each feasible
  // block placement covers, so one sweep marks every coverable cell.
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const prev = j * W;
    const next = (j + 1) * W;
    for (let s = 0; s + len <= L; s++) {
      if (hasEmpty(s, s + len)) continue;
      const left =
        j === 0 ? fwd[s] === 1 : s >= 1 && cells[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1
          ? bwd[k * W + e] === 1
          : e < L && cells[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      cover[s]++;
      cover[e]--;
    }
  }

  let run = 0;
  for (let c = 0; c < L; c++) {
    run += cover[c];
    const mayFill = run > 0;
    const mayEmpty = canEmpty[c] === 1;
    if (!mayFill && !mayEmpty) return false;
    forced[c] = mayFill && mayEmpty ? UNKNOWN : mayFill ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation over the whole grid, driven by a work queue
// ---------------------------------------------------------------------------

// A puzzle: width, height, rows[y] and cols[x] are clue arrays.
function parsePuzzle(text) {
  const raw = text.split('\n');
  // Drop the trailing empty line the final newline leaves, but keep any
  // blank clue line in the middle (it means "no blocks").
  while (raw.length > 0 && raw[raw.length - 1].trim() === '') raw.pop();
  const [width, height] = raw[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    const t = s.trim();
    return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let y = 0; y < height; y++) rows.push(clue(raw[1 + y] ?? ''));
  const cols = [];
  for (let x = 0; x < width; x++) cols.push(clue(raw[1 + height + x] ?? ''));
  return { width, height, rows, cols };
}

// propagate(p, cells, work, seeds) drains the queue of lines to solve: line
// ids 0..H-1 are rows, H..H+W-1 are columns. `seeds` is null for "every line"
// or a list of line ids to start from. `work.n` counts line analyses.
// Returns 'solved' | 'stuck' | 'contradiction'.
function propagate(p, cells, work, seeds) {
  const W = p.width;
  const H = p.height;
  const total = H + W;
  const inQueue = new Uint8Array(total);
  const queue = [];
  let head = 0;
  const enqueue = (id) => {
    if (!inQueue[id]) {
      inQueue[id] = 1;
      queue.push(id);
    }
  };
  if (seeds === null) {
    for (let id = 0; id < total; id++) enqueue(id);
  } else {
    for (const id of seeds) enqueue(id);
  }
  const lineBuf = new Int8Array(Math.max(W, H));
  const forced = new Int8Array(Math.max(W, H));
  while (head < queue.length) {
    const id = queue[head++];
    inQueue[id] = 0;
    const isRow = id < H;
    const index = isRow ? id : id - H;
    const len = isRow ? W : H;
    const clue = isRow ? p.rows[index] : p.cols[index];
    for (let i = 0; i < len; i++) {
      lineBuf[i] = isRow ? cells[index * W + i] : cells[i * W + index];
    }
    work.n++;
    if (!analyseLine(lineBuf.subarray(0, len), clue, forced.subarray(0, len))) {
      return 'contradiction';
    }
    for (let i = 0; i < len; i++) {
      if (forced[i] === UNKNOWN || forced[i] === lineBuf[i]) continue;
      if (isRow) {
        cells[index * W + i] = forced[i];
        enqueue(H + i);
      } else {
        cells[i * W + index] = forced[i];
        enqueue(i);
      }
    }
  }
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === UNKNOWN) return 'stuck';
  }
  return 'solved';
}

// Trial: copy `cells`, force one cell, propagate from the two lines through
// it. Returns { status, grid } or null when the work budget is spent.
function trial(p, cells, cell, value, work, budgetLeft) {
  const next = cells.slice();
  next[cell] = value;
  const W = p.width;
  const H = p.height;
  const before = work.n;
  const status = propagate(p, next, work, [(cell / W) | 0, H + (cell % W)]);
  if (work.n - before > budgetLeft) return null;
  return { status, grid: next };
}

// ---------------------------------------------------------------------------
// Root probing
// ---------------------------------------------------------------------------

// probe(p, cells, work, budget): propagate to a fixed point, then try every
// unknown cell both ways, most constrained cells first (a cell counts as
// constrained by the fewer unknowns of its row and column). A value that
// contradicts is ruled out; where neither contradicts, cells both trials
// agree on are kept. Passes repeat while they settle cells. Returns the
// status after probing; 'stuck' means the budget ran out or probing stopped
// helping, and the search takes over from the settled grid.
function probe(p, cells, work, budget) {
  const W = p.width;
  const H = p.height;
  let status = propagate(p, cells, work, null);
  if (status !== 'stuck') return status;
  const unknownCount = () => {
    let n = 0;
    for (let i = 0; i < cells.length; i++) if (cells[i] === UNKNOWN) n++;
    return n;
  };
  for (let pass = 0; pass < 10; pass++) {
    const before = unknownCount();
    let moved = false;
    // Order the unknown cells by how constrained they are.
    const rowUnk = new Int32Array(H);
    const colUnk = new Int32Array(W);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) if (cells[y * W + x] === UNKNOWN) rowUnk[y]++;
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) if (cells[y * W + x] === UNKNOWN) colUnk[x]++;
    }
    const order = [];
    for (let i = 0; i < cells.length; i++) {
      if (cells[i] === UNKNOWN) {
        order.push(i);
      }
    }
    order.sort((a, b) => {
      const ka = Math.min(rowUnk[(a / W) | 0], colUnk[a % W]);
      const kb = Math.min(rowUnk[(b / W) | 0], colUnk[b % W]);
      return ka - kb || a - b;
    });
    for (const cell of order) {
      if (cells[cell] !== UNKNOWN) continue;
      if (work.n > budget) return 'stuck';
      const a = trial(p, cells, cell, FILLED, work, budget - work.n);
      if (a === null) return 'stuck';
      if (a.status === 'solved') {
        cells.set(a.grid);
        return 'solved';
      }
      const b = trial(p, cells, cell, EMPTY, work, budget - work.n);
      if (b === null) return 'stuck';
      if (b.status === 'solved' && a.status === 'contradiction') {
        cells.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return 'contradiction';
      }
      if (a.status === 'contradiction') {
        cells.set(b.grid);
        moved = true;
      } else if (b.status === 'contradiction') {
        cells.set(a.grid);
        moved = true;
      } else {
        // Neither trial contradicts: keep every cell both agree on.
        let changed = false;
        for (let i = 0; i < cells.length; i++) {
          if (cells[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            cells[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          const s = propagate(p, cells, work, null);
          if (s !== 'stuck') return s;
          moved = true;
        }
      }
    }
    if (!moved) break;
    status = propagate(p, cells, work, null);
    if (status !== 'stuck') return status;
    // A pass that settles almost nothing means probing has run out of
    // leverage here (long lines, many placements): stop burning work on it
    // and let the search take over.
    const settled = before - unknownCount();
    if (settled < Math.max(8, before / 200)) break;
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Line-placement probing
// ---------------------------------------------------------------------------

// probeLines(p, cells, work, budget): stronger than single-cell probing on
// long lines, where one cell rarely decides anything. For each line with few
// consistent placements, try every placement in turn and propagate from it:
// a placement that contradicts is ruled out, and the cells every surviving
// placement agrees on are kept. Lines are tried most constrained first
// (fewest placements). Bounded by a work budget in line analyses; returns
// the status after probing.
const MAX_PROBE_PLACEMENTS = 24;

function probeLines(p, cells, work, budget) {
  const W = p.width;
  const H = p.height;
  const total = H + W;
  const lineBuf = new Int8Array(Math.max(W, H));
  for (let pass = 0; pass < 6; pass++) {
    let status = propagate(p, cells, work, null);
    if (status !== 'stuck') return status;
    // Rank the lines by placement count, most constrained first.
    const ranked = [];
    for (let id = 0; id < total; id++) {
      const isRow = id < H;
      const index = isRow ? id : id - H;
      const len = isRow ? W : H;
      const clue = isRow ? p.rows[index] : p.cols[index];
      for (let i = 0; i < len; i++) {
        lineBuf[i] = isRow ? cells[index * W + i] : cells[i * W + index];
      }
      const { count } = walkPlacements(lineBuf.subarray(0, len), clue, MAX_PROBE_PLACEMENTS, false);
      // count == MAX_PROBE_PLACEMENTS + 1 means the count hit the cap: the
      // true count is larger and enumerating would miss placements, so such
      // a line must not be probed at all — a missed placement could be the
      // solution's, and every enumerated one contradicting would fake a
      // contradiction for the whole puzzle.
      if (count > 1 && count <= MAX_PROBE_PLACEMENTS) ranked.push({ id, isRow, index, count });
    }
    ranked.sort((a, b) => a.count - b.count || a.id - b.id);
    let moved = false;
    for (const { isRow, index, count } of ranked) {
      if (work.n > budget) return 'stuck';
      const len = isRow ? W : H;
      const clue = isRow ? p.rows[index] : p.cols[index];
      for (let i = 0; i < len; i++) {
        lineBuf[i] = isRow ? cells[index * W + i] : cells[i * W + index];
      }
      const line = lineBuf.slice(0, len);
      const { placements } = walkPlacements(line, clue, count, true);
      const survivors = [];
      for (const place of placements) {
        if (work.n > budget) return 'stuck';
        const next = cells.slice();
        const seeds = [];
        for (let i = 0; i < len; i++) {
          if (place[i] === line[i]) continue;
          if (isRow) {
            next[index * W + i] = place[i];
            seeds.push(H + i);
          } else {
            next[i * W + index] = place[i];
            seeds.push(i);
          }
        }
        const st = propagate(p, next, work, seeds);
        if (st === 'contradiction') continue;
        if (st === 'solved') {
          cells.set(next);
          return 'solved';
        }
        survivors.push(next);
      }
      if (survivors.length === 0) return 'contradiction';
      // Keep the cells every surviving placement agrees on.
      let changed = false;
      for (let i = 0; i < len; i++) {
        if (line[i] !== UNKNOWN) continue;
        const at = isRow ? index * W + i : i * W + index;
        const v = survivors[0][at];
        if (v === UNKNOWN) continue;
        let agree = true;
        for (let s = 1; s < survivors.length; s++) {
          if (survivors[s][at] !== v) {
            agree = false;
            break;
          }
        }
        if (agree) {
          cells[at] = v;
          changed = true;
        }
      }
      if (changed) {
        moved = true;
        const s = propagate(p, cells, work, null);
        if (s !== 'stuck') return s;
      }
    }
    if (!moved) break;
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Line placements: counting and enumerating
// ---------------------------------------------------------------------------

// A placement lays the clue's blocks on a line without contradicting its
// known cells. Counting and enumerating share one walk: blocks are laid left
// to right; the gap before a block holds no known filled cell, a block holds
// no known empty cell, and the cell before a block is never a known filled
// cell (it would belong to no block).
function walkPlacements(line, clue, cap, collect) {
  const L = line.length;
  const k = clue.length;
  const suffix = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) suffix[j] = suffix[j + 1] + clue[j] + 1;
  const placed = new Int8Array(L).fill(EMPTY);
  const out = collect ? [] : null;
  let count = 0;

  function rec(j, minPos) {
    if (count > cap) return;
    // The cell right after the previous block is a separator: it must not
    // be a known filled cell, whatever start the next block takes.
    if (minPos > 0 && line[minPos - 1] === FILLED) return;
    if (j === k) {
      // Cells from the separator after the last block on must hold no known
      // filled cell: minPos - 1 is that separator (minPos is one past the
      // last block's end).
      const from = minPos > 0 ? minPos - 1 : 0;
      for (let i = from; i < L; i++) {
        if (line[i] === FILLED) return;
      }
      count++;
      if (collect) out.push(placed.slice());
      return;
    }
    const len = clue[j];
    const lastStart = L - suffix[j] + 1;
    for (let s = minPos; s <= lastStart; s++) {
      // Gap [minPos, s) must hold no known filled cell; once it does, later
      // starts only widen the gap, so stop.
      let gapOk = true;
      for (let i = minPos; i < s; i++) {
        if (line[i] === FILLED) {
          gapOk = false;
          break;
        }
      }
      if (!gapOk) break;
      if (s > 0 && line[s - 1] === FILLED) continue;
      let blockOk = true;
      for (let i = s; i < s + len; i++) {
        if (line[i] === EMPTY) {
          blockOk = false;
          break;
        }
      }
      if (!blockOk) continue;
      for (let i = s; i < s + len; i++) placed[i] = FILLED;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) placed[i] = EMPTY;
      if (count > cap) return;
    }
  }
  rec(0, 0);
  return { count, placements: out };
}

// ---------------------------------------------------------------------------
// Depth-first search
// ---------------------------------------------------------------------------

// Branch on the line with the fewest consistent placements (more than one):
// few placements means each trial settles a lot. Rows are tried before
// columns, lower indexes first, so the walk is deterministic. Placement
// counts are only ever needed up to MAX_BRANCH (a line with more placements
// than that is branched on by cell instead), so counting stops there: an
// uncapped count could walk an enormous placement tree on a free line.
const MAX_BRANCH = 64;
// Placement counting is the search's hot spot, so only the lines with the
// fewest unknown cells are counted: the line with the fewest consistent
// placements is almost always among them, and counting every line of a
// 70-wide puzzle at every node would dominate the run. The fallback is the
// line with the fewest unknown cells, branched on by cell.
const BRANCH_CANDIDATES = 10;

function pickBranchLine(p, cells) {
  const W = p.width;
  const H = p.height;
  const cands = [];
  const lineBuf = new Int8Array(Math.max(W, H));
  const scan = (isRow, index, len) => {
    let unknown = 0;
    for (let i = 0; i < len; i++) {
      const v = isRow ? cells[index * W + i] : cells[i * W + index];
      if (v === UNKNOWN) unknown++;
    }
    if (unknown === 0) return;
    // Keep the BRANCH_CANDIDATES lines with the fewest unknowns, rows
    // before columns, lower indexes first on ties.
    if (cands.length < BRANCH_CANDIDATES || unknown < cands[cands.length - 1].unknown) {
      cands.push({ isRow, index, unknown });
      cands.sort((a, b) => a.unknown - b.unknown);
      if (cands.length > BRANCH_CANDIDATES) cands.pop();
    }
  };
  for (let y = 0; y < H; y++) scan(true, y, W);
  for (let x = 0; x < W; x++) scan(false, x, H);
  if (cands.length === 0) return null;
  let best = null;
  let bestCount = MAX_BRANCH + 1;
  for (const c of cands) {
    const len = c.isRow ? W : H;
    const clue = c.isRow ? p.rows[c.index] : p.cols[c.index];
    for (let i = 0; i < len; i++) {
      lineBuf[i] = c.isRow ? cells[c.index * W + i] : cells[i * W + c.index];
    }
    const { count } = walkPlacements(
      lineBuf.subarray(0, len),
      clue,
      Math.min(MAX_BRANCH, bestCount - 1),
      false,
    );
    if (count > 1 && count < bestCount) {
      bestCount = count;
      best = { isRow: c.isRow, index: c.index, count };
    }
  }
  return best ?? { isRow: cands[0].isRow, index: cands[0].index, count: Infinity };
}

// Whether a fully known grid satisfies every clue, checked directly.
function verifyGrid(p, cells) {
  const W = p.width;
  const H = p.height;
  const matches = (clue, get, n) => {
    let j = 0;
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === FILLED) run++;
      else if (run > 0) {
        if (j >= clue.length || clue[j] !== run) return false;
        j++;
        run = 0;
      }
    }
    if (run > 0) {
      if (j >= clue.length || clue[j] !== run) return false;
      j++;
    }
    return j === clue.length;
  };
  for (let y = 0; y < H; y++) {
    if (!matches(p.rows[y], (i) => cells[y * W + i], W)) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!matches(p.cols[x], (i) => cells[i * W + x], H)) return false;
  }
  return true;
}

function search(p, cells, budget) {
  // budget: {nodes} left, shared and mutated; work counts line analyses.
  const work = { n: 0 };
  const W = p.width;
  const H = p.height;

  // A child node only re-solves the lines its branch touched: the caller
  // marks exactly the perpendicular lines whose cells changed value, so
  // propagation after a branch is incremental instead of a full re-solve.
  // The root grid comes from probing, already at a fixed point, so its
  // first visit skips propagation (settled) and only checks for a full grid.
  function visit(g, seeds, settled) {
    if (budget.nodes <= 0) return null;
    budget.nodes--;
    let status;
    if (settled) {
      let unknown = false;
      for (let i = 0; i < g.length; i++) {
        if (g[i] === UNKNOWN) {
          unknown = true;
          break;
        }
      }
      status = unknown ? 'stuck' : verifyGrid(p, g) ? 'solved' : 'contradiction';
    } else {
      status = propagate(p, g, work, seeds);
    }
    if (status === 'solved') return g;
    if (status === 'contradiction') return null;

    const branch = pickBranchLine(p, g);
    if (branch === null) return null; // No line can move: should not happen.
    const len = branch.isRow ? W : H;
    const line = new Int8Array(len);
    for (let i = 0; i < len; i++) {
      line[i] = branch.isRow ? g[branch.index * W + i] : g[i * W + branch.index];
    }
    const clue = branch.isRow ? p.rows[branch.index] : p.cols[branch.index];

    if (branch.count <= MAX_BRANCH) {
      const { placements } = walkPlacements(line, clue, branch.count, true);
      for (const place of placements) {
        const next = g.slice();
        const changed = [];
        for (let i = 0; i < len; i++) {
          if (place[i] === line[i]) continue;
          if (branch.isRow) {
            next[branch.index * W + i] = place[i];
            changed.push(H + i);
          } else {
            next[i * W + branch.index] = place[i];
            changed.push(i);
          }
        }
        const found = visit(next, changed, false);
        if (found) return found;
        if (budget.nodes <= 0) return null;
      }
      return null;
    }

    // Very many placements: branch on the line's first unknown cell instead.
    let cell = -1;
    for (let i = 0; i < len; i++) {
      if (line[i] === UNKNOWN) {
        cell = branch.isRow ? branch.index * W + i : i * W + branch.index;
        break;
      }
    }
    for (const v of [FILLED, EMPTY]) {
      const next = g.slice();
      next[cell] = v;
      const found = visit(next, [(cell / W) | 0, H + (cell % W)], false);
      if (found) return found;
      if (budget.nodes <= 0) return null;
    }
    return null;
  }

  const found = visit(cells, [], true);
  return { grid: found, work: work.n };
}

// ---------------------------------------------------------------------------
// One puzzle, end to end
// ---------------------------------------------------------------------------

function solvePuzzle(p) {
  const area = p.width * p.height;
  const cells = new Int8Array(area);
  const work = { n: 0 };

  // Probing first: it often cracks outright the puzzles line solving leaves
  // stuck, and its budget is in line analyses, never in seconds. The budget
  // scales with the puzzle so a mid-size puzzle gets the tens of thousands
  // of line analyses its probe needs; probing stops early on its own when a
  // pass settles almost nothing. Big puzzles get a small probe budget:
  // their long lines give single-cell trials almost no leverage, so a long
  // probe there only burns the set's wall budget.
  const probeBudget =
    area <= 2600 ? Math.min(200000, 20000 + area * 40) : 30000;
  const probed = probe(p, cells, work, probeBudget);
  if (probed === 'solved') return { grid: cells, solved: true, work: work.n };
  if (probed === 'contradiction') return { grid: cells, solved: false, work: work.n };

  // Line-placement probing: on the big puzzles single-cell trials have
  // almost no leverage, so try whole-line placements instead. Small puzzles
  // rarely need it — cell probing plus search already settles them — so it
  // runs there only on a small budget.
  const lineProbeBudget = area <= 2600 ? 20000 : 60000;
  const lineProbed = probeLines(p, cells, work, work.n + lineProbeBudget);
  if (lineProbed === 'solved') return { grid: cells, solved: true, work: work.n };
  if (lineProbed === 'contradiction') return { grid: cells, solved: false, work: work.n };

  // Search, branching on whole-line placements. The node budget is a count
  // of work, never time: small and mid-size puzzles get a generous budget
  // (their trees are small once probing has run), while the 60-to-70
  // puzzles get a bounded share each, so one hard puzzle can never eat the
  // set's whole wall budget.
  const budget = { nodes: area <= 2600 ? 8000 : 2500 };
  const { grid: found, work: searchWork } = search(p, cells, budget);
  if (found) return { grid: found, solved: true, work: work.n + searchWork };
  return { grid: cells, solved: false, work: work.n + searchWork };
}

// ---------------------------------------------------------------------------
// Driver: every instance of the set in one run
// ---------------------------------------------------------------------------

function gridText(p, cells) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let line = '';
    for (let x = 0; x < p.width; x++) {
      line += cells[y * p.width + x] === FILLED ? '#' : '.';
    }
    out.push(line);
  }
  return out.join('\n') + '\n';
}

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(INPUT).sort()) {
  const p = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solvePuzzle(p);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(p, grid));
}
