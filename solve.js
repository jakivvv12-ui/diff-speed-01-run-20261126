// Fast makefun-diff/1: same patch as the reference rule, computed with integer line ids and a
// typed-array Myers search that records each step's choice instead of allocating path objects.

const CONTEXT = 3;

function splitLines(text) {
  const lines = [];
  let start = 0;
  let idx = text.indexOf('\n', start);
  while (idx !== -1) {
    lines.push(text.slice(start, idx + 1));
    start = idx + 1;
    idx = text.indexOf('\n', start);
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

function pushLine(out, op, line) {
  if (line.charCodeAt(line.length - 1) === 10) out.push(op, line);
  else out.push(op, line, '\n%\n');
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = splitLines(input.old);
  const b = splitLines(input.new);
  const n = a.length;
  const m = b.length;
  const minNM = n < m ? n : m;
  let prefix = 0;
  while (prefix < minNM && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  const maxSuffix = minNM - prefix;
  while (suffix < maxSuffix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const an = n - prefix - suffix;
  const bn = m - prefix - suffix;

  const co = [];
  const cp = [];
  const cd = [];
  const ci = [];
  let deleted = 0;
  let inserted = 0;
  let o = prefix;
  let p = prefix;
  const pushSeg = (kind, count) => {
    if (count <= 0) return;
    if (kind === 0) {
      o += count;
      p += count;
      return;
    }
    const last = co.length - 1;
    if (last >= 0 && co[last] + cd[last] === o && cp[last] + ci[last] === p) {
      if (kind === 1) {
        cd[last] += count;
        o += count;
        deleted += count;
      } else {
        ci[last] += count;
        p += count;
        inserted += count;
      }
    } else if (kind === 1) {
      co.push(o);
      cp.push(p);
      cd.push(count);
      ci.push(0);
      o += count;
      deleted += count;
    } else {
      co.push(o);
      cp.push(p);
      cd.push(0);
      ci.push(count);
      p += count;
      inserted += count;
    }
  };

  if (an === 0) {
    pushSeg(2, bn);
  } else if (bn === 0) {
    pushSeg(1, an);
  } else {
    const map = new Map();
    const aIds = new Int32Array(an);
    const bIds = new Int32Array(bn);
    let nextId = 0;
    for (let i = 0; i < an; i++) {
      const line = a[prefix + i];
      let id = map.get(line);
      if (id === undefined) {
        id = nextId++;
        map.set(line, id);
      }
      aIds[i] = id;
    }
    const aIdCount = nextId;
    let hasCommon = false;
    for (let i = 0; i < bn; i++) {
      const line = b[prefix + i];
      let id = map.get(line);
      if (id === undefined) {
        id = nextId++;
        map.set(line, id);
      } else if (id < aIdCount) {
        hasCommon = true;
      }
      bIds[i] = id;
    }
    if (!hasCommon) {
      pushSeg(1, an);
      pushSeg(2, bn);
    } else {
      // An upper bound on the edit distance from a common subsequence: lines unique to both
      // texts, their longest increasing run as anchors, and exact segment matches between
      // anchors. Diagonals that cannot reach the end within the bound are pruned below; no
      // shortest path is ever pruned, so the script is unchanged.
      const cntA = new Int32Array(nextId);
      const cntB = new Int32Array(nextId);
      const posB = new Int32Array(nextId);
      for (let i = 0; i < an; i++) cntA[aIds[i]]++;
      for (let j = 0; j < bn; j++) {
        cntB[bIds[j]]++;
        posB[bIds[j]] = j;
      }
      const seqB = [];
      const seqA = [];
      for (let i = 0; i < an; i++) {
        const v = aIds[i];
        if (cntA[v] === 1 && cntB[v] === 1) {
          seqB.push(posB[v]);
          seqA.push(i);
        }
      }
      const tails = [];
      const tailIdx = [];
      const lisPrev = new Int32Array(seqB.length).fill(-1);
      for (let i = 0; i < seqB.length; i++) {
        const x = seqB[i];
        let lo = 0;
        let hi = tails.length;
        while (lo < hi) {
          const mid = (lo + hi) >> 1;
          if (tails[mid] < x) lo = mid + 1;
          else hi = mid;
        }
        if (lo > 0) lisPrev[i] = tailIdx[lo - 1];
        tails[lo] = x;
        tailIdx[lo] = i;
      }
      const anchors = [];
      for (let cur = tailIdx.length > 0 ? tailIdx[tails.length - 1] : -1; cur !== -1; cur = lisPrev[cur]) anchors.push(cur);
      anchors.reverse();
      const segMatches = (a0, a1, b0, b1) => {
        const la = a1 - a0;
        const lb = b1 - b0;
        if (la <= 0 || lb <= 0 || la * lb > 8192) return 0;
        let prevRow = new Int32Array(lb + 1);
        let curRow = new Int32Array(lb + 1);
        for (let i = 0; i < la; i++) {
          const av = aIds[a0 + i];
          for (let j = 0; j < lb; j++) {
            curRow[j + 1] = av === bIds[b0 + j] ? prevRow[j] + 1 : prevRow[j + 1] > curRow[j] ? prevRow[j + 1] : curRow[j];
          }
          const tmp = prevRow;
          prevRow = curRow;
          curRow = tmp;
        }
        return prevRow[lb];
      };
      let ubMatches = anchors.length;
      let pa = -1;
      let pb = -1;
      for (const idx of anchors) {
        ubMatches += segMatches(pa + 1, seqA[idx], pb + 1, seqB[idx]);
        pa = seqA[idx];
        pb = seqB[idx];
      }
      ubMatches += segMatches(pa + 1, an, pb + 1, bn);
      const maxEdit = an + bn - 2 * ubMatches;
      const offset = maxEdit;
      const diffK = an - bn;
      const V = new Int32Array(2 * maxEdit + 1).fill(-1);
      const choices = [];
      const pres = [];
      let x0 = 0;
      const lim0 = an < bn ? an : bn;
      while (x0 < lim0 && aIds[x0] === bIds[x0]) x0++;
      V[offset] = x0;
      choices[0] = new Int8Array(1);
      pres[0] = new Int32Array(1);
      let D = x0 === an && diffK === 0 ? 0 : -1;
      for (let d = 1; D < 0 && d <= maxEdit; d++) {
        const chArr = new Int8Array(d + 1);
        const preArr = new Int32Array(d + 1);
        choices[d] = chArr;
        pres[d] = preArr;
        const slack = maxEdit - d;
        let kMin = diffK - slack;
        if (kMin < -d) kMin = -d;
        let kMax = diffK + slack;
        if (kMax > d) kMax = d;
        if (((kMin + d) & 1) !== 0) kMin++;
        for (let k = kMin; k <= kMax; k += 2) {
          const j = (k + d) >> 1;
          const idx = k + offset;
          const vDelPrev = k > -d ? V[idx - 1] : -1;
          const vInsPrev = k < d ? V[idx + 1] : -1;
          const delValid = vDelPrev !== -1 && vDelPrev < an;
          const insValid = vInsPrev !== -1 && vInsPrev - k - 1 < bn;
          if (!delValid && !insValid) {
            V[idx] = -1;
            chArr[j] = -1;
            continue;
          }
          let x;
          let ch;
          if (delValid && (!insValid || vDelPrev + 1 >= vInsPrev)) {
            x = vDelPrev + 1;
            ch = 0;
          } else {
            x = vInsPrev;
            ch = 1;
          }
          preArr[j] = x;
          chArr[j] = ch;
          let lim = bn + k;
          if (lim > an) lim = an;
          while (x < lim && aIds[x] === bIds[x - k]) x++;
          V[idx] = x;
          if (x === an && k === diffK) {
            D = d;
            break;
          }
        }
      }
      if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');
      const revK = [];
      const revC = [];
      let x = an;
      let y = bn;
      for (let d = D; d > 0; d--) {
        const k = x - y;
        const j = (k + d) >> 1;
        const ch = choices[d][j];
        const pre = pres[d][j];
        const snake = x - pre;
        if (snake > 0) {
          revK.push(0);
          revC.push(snake);
        }
        if (ch === 0) {
          revK.push(1);
          revC.push(1);
          x = pre - 1;
          y = x - (k - 1);
        } else {
          revK.push(2);
          revC.push(1);
          x = pre;
          y = x - (k + 1);
        }
      }
      if (x > 0) {
        revK.push(0);
        revC.push(x);
      }
      for (let i = revK.length - 1; i >= 0; i--) pushSeg(revK[i], revC[i]);
    }
  }

  const hunkStarts = [];
  for (let i = 0; i < co.length; i++) {
    if (i === 0 || co[i] - (co[i - 1] + cd[i - 1]) > 2 * CONTEXT) hunkStarts.push(i);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunkStarts.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let h = 0; h < hunkStarts.length; h++) {
    const startIdx = hunkStarts[h];
    const endIdx = (h + 1 < hunkStarts.length ? hunkStarts[h + 1] : co.length) - 1;
    const firstO = co[startIdx];
    const firstP = cp[startIdx];
    const lastO = co[endIdx];
    const lastD = cd[endIdx];
    const lastP = cp[endIdx];
    const lastI = ci[endIdx];
    const oldStart = firstO > CONTEXT ? firstO - CONTEXT : 0;
    const newStart = firstP - (firstO - oldStart);
    let after = n - (lastO + lastD);
    if (after > CONTEXT) after = CONTEXT;
    const oldEnd = lastO + lastD + after;
    const newEnd = lastP + lastI + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let i = startIdx; i <= endIdx; i++) {
      for (; at < co[i]; at++) pushLine(out, '=', a[at]);
      for (let t = 0; t < cd[i]; t++) pushLine(out, '-', a[co[i] + t]);
      for (let t = 0; t < ci[i]; t++) pushLine(out, '+', b[cp[i] + t]);
      at = co[i] + cd[i];
    }
    for (; at < oldEnd; at++) pushLine(out, '=', a[at]);
  }
  return out.join('');
}
