function splitLines(text) {
  const parts = text.split('\n');
  const count = parts.length - (parts[parts.length - 1] === '' ? 1 : 0);
  return { parts, count, endsWithNewline: text.length > 0 && text.charCodeAt(text.length - 1) === 10 };
}

function lineHasNewline(lines, index) {
  return index < lines.count - 1 || lines.endsWithNewline;
}

function equalLine(a, ai, b, bi) {
  return a.parts[ai] === b.parts[bi] && lineHasNewline(a, ai) === lineHasNewline(b, bi);
}

function appendRun(runs, kind, count) {
  if (count <= 0) return;
  const last = runs[runs.length - 1];
  if (last && last[0] === kind) last[1] += count;
  else runs.push([kind, count]);
}

function reverseRuns(runs) {
  runs.reverse();
  const merged = [];
  for (const [kind, count] of runs) appendRun(merged, kind, count);
  return merged;
}

function frontierValue(frontier, k) {
  if (k < -frontier.distance || k > frontier.distance || ((k + frontier.distance) & 1) !== 0) return -2;
  return frontier.values[k + frontier.distance];
}

// Run deletion-preferred Myers on slices of integer line IDs.
function myers(oldIds, oldStart, oldEnd, newIds, newStart, newEnd) {
  const oldLength = oldEnd - oldStart;
  const newLength = newEnd - newStart;
  const trace = [];
  let distance = -1;
  let endK = 0;

  for (let d = 0; d <= oldLength + newLength; d++) {
    const values = new Int32Array(2 * d + 1);
    values.fill(-2);
    const frontier = { distance: d, values };

    for (let k = -d; k <= d; k += 2) {
      let oldPos;
      if (d === 0) {
        oldPos = -1;
      } else {
        const previous = trace[d - 1];
        const fromDelete = frontierValue(previous, k - 1);
        const deletePos = fromDelete + 1;
        const deleteValid = fromDelete >= -1 && deletePos < oldLength;

        const fromInsert = frontierValue(previous, k + 1);
        const insertNewPos = fromInsert - k;
        const insertValid = fromInsert >= -1 && insertNewPos < newLength;

        if (deleteValid && (!insertValid || deletePos >= fromInsert)) oldPos = deletePos;
        else if (insertValid) oldPos = fromInsert;
        else continue;
      }

      let newPos = oldPos - k;
      while (oldPos + 1 < oldLength && newPos + 1 < newLength &&
             oldIds[oldStart + oldPos + 1] === newIds[newStart + newPos + 1]) {
        oldPos++;
        newPos++;
      }
      values[k + d] = oldPos;
      if (oldPos === oldLength - 1 && newPos === newLength - 1) {
        distance = d;
        endK = k;
        break;
      }
    }
    trace.push(frontier);
    if (distance !== -1) break;
  }

  const backwards = [];
  let k = endK;
  let oldPos = frontierValue(trace[distance], k);
  for (let d = distance; d > 0; d--) {
    const previous = trace[d - 1];
    const fromDelete = frontierValue(previous, k - 1);
    const deletePos = fromDelete + 1;
    const deleteValid = fromDelete >= -1 && deletePos < oldLength;
    const fromInsert = frontierValue(previous, k + 1);
    const insertNewPos = fromInsert - k;
    const insertValid = fromInsert >= -1 && insertNewPos < newLength;

    let edit;
    let afterEditOld;
    if (deleteValid && (!insertValid || deletePos >= fromInsert)) {
      edit = 'D';
      afterEditOld = deletePos;
      k--;
    } else {
      edit = 'I';
      afterEditOld = fromInsert;
      k++;
    }
    appendRun(backwards, 'K', oldPos - afterEditOld);
    appendRun(backwards, edit, 1);
    oldPos = frontierValue(previous, k);
  }
  appendRun(backwards, 'K', oldPos + 1);
  return reverseRuns(backwards);
}

function internMiddle(oldLines, oldStart, oldEnd, newLines, newStart, newEnd) {
  const interned = new Map();
  let nextId = 0;

  function idFor(lines, index) {
    const part = lines.parts[index];
    let ids = interned.get(part);
    if (ids === undefined) {
      ids = [-1, -1];
      interned.set(part, ids);
    }
    const slot = lineHasNewline(lines, index) ? 0 : 1;
    if (ids[slot] < 0) ids[slot] = nextId++;
    return ids[slot];
  }

  const oldIds = new Int32Array(oldEnd - oldStart);
  const newIds = new Int32Array(newEnd - newStart);
  for (let i = oldStart; i < oldEnd; i++) oldIds[i - oldStart] = idFor(oldLines, i);
  for (let i = newStart; i < newEnd; i++) newIds[i - newStart] = idFor(newLines, i);
  return { oldIds, newIds };
}

function findAnchors(oldIds, newIds) {
  const counts = new Map();
  for (let i = 0; i < oldIds.length; i++) {
    const id = oldIds[i];
    let entry = counts.get(id);
    if (entry === undefined) {
      entry = [0, 0, -1, -1];
      counts.set(id, entry);
    }
    entry[0]++;
    entry[2] = i;
  }
  for (let j = 0; j < newIds.length; j++) {
    const id = newIds[j];
    let entry = counts.get(id);
    if (entry === undefined) {
      entry = [0, 0, -1, -1];
      counts.set(id, entry);
    }
    entry[1]++;
    entry[3] = j;
  }

  const candidates = [];
  for (let i = 0; i < oldIds.length; i++) {
    const entry = counts.get(oldIds[i]);
    if (entry[0] === 1 && entry[1] === 1) candidates.push({ i, j: entry[3] });
  }
  if (candidates.length === 0) return { candidates, inLis: new Uint8Array(0), counts };

  const tails = [];
  const tailCandidate = [];
  const predecessor = new Int32Array(candidates.length);
  predecessor.fill(-1);
  for (let c = 0; c < candidates.length; c++) {
    const j = candidates[c].j;
    let low = 0;
    let high = tails.length;
    while (low < high) {
      const mid = (low + high) >>> 1;
      if (tails[mid] < j) low = mid + 1;
      else high = mid;
    }
    if (low > 0) predecessor[c] = tailCandidate[low - 1];
    tails[low] = j;
    tailCandidate[low] = c;
  }

  const inLis = new Uint8Array(candidates.length);
  let cursor = tailCandidate[tails.length - 1];
  while (cursor >= 0) {
    inLis[cursor] = 1;
    cursor = predecessor[cursor];
  }
  return { candidates, inLis, counts };
}

function guardAnchors(found, oldIds, newIds, prefix, oldCount, newCount, suffix) {
  const { candidates, inLis, counts } = found;
  const oldSuffixStart = oldCount - suffix;
  const newSuffixStart = newCount - suffix;

  function uniqueMiddleMatch(oldIndex, newIndex) {
    if (oldIndex < prefix || oldIndex >= oldSuffixStart ||
        newIndex < prefix || newIndex >= newSuffixStart) return false;
    const id = oldIds[oldIndex - prefix];
    if (id !== newIds[newIndex - prefix]) return false;
    const entry = counts.get(id);
    return entry !== undefined && entry[0] === 1 && entry[1] === 1;
  }

  function beforeMatches(anchor) {
    const oldIndex = prefix + anchor.i - 1;
    const newIndex = prefix + anchor.j - 1;
    if (oldIndex < 0 || newIndex < 0) return false;
    if (oldIndex < prefix || newIndex < prefix) {
      return oldIndex < prefix && newIndex < prefix && oldIndex === newIndex;
    }
    return uniqueMiddleMatch(oldIndex, newIndex);
  }

  function afterMatches(anchor) {
    const oldIndex = prefix + anchor.i + 1;
    const newIndex = prefix + anchor.j + 1;
    if (oldIndex >= oldCount || newIndex >= newCount) return false;
    if (oldIndex >= oldSuffixStart || newIndex >= newSuffixStart) {
      return oldIndex >= oldSuffixStart && newIndex >= newSuffixStart &&
        oldIndex - oldSuffixStart === newIndex - newSuffixStart;
    }
    return uniqueMiddleMatch(oldIndex, newIndex);
  }

  const kept = new Uint8Array(candidates.length);
  for (let c = 0; c < candidates.length; c++) {
    if (inLis[c] && (beforeMatches(candidates[c]) || afterMatches(candidates[c]))) kept[c] = 1;
  }

  for (let dropped = 0; dropped < candidates.length; dropped++) {
    if (inLis[dropped]) continue;
    const candidate = candidates[dropped];
    const firstNearby = Math.max(0, dropped - 5);
    const afterNearby = Math.min(candidates.length, dropped + 6);
    for (let anchor = firstNearby; anchor < afterNearby; anchor++) {
      if (!kept[anchor]) continue;
      const keptAnchor = candidates[anchor];
      const di = candidate.i - keptAnchor.i;
      if (Math.abs(di) <= 2 && di * (candidate.j - keptAnchor.j) < 0) kept[anchor] = 0;
    }
  }

  const anchors = [];
  for (let c = 0; c < candidates.length;) {
    if (!kept[c]) {
      c++;
      continue;
    }
    let end = c + 1;
    while (end < candidates.length && kept[end] &&
           candidates[end].i === candidates[end - 1].i + 1 &&
           candidates[end].j === candidates[end - 1].j + 1) end++;
    if (end - c >= 6) {
      for (let at = c; at < end; at++) anchors.push(candidates[at]);
    }
    c = end;
  }
  return anchors;
}

function anchoredRuns(oldIds, newIds, anchors) {
  const runs = [];
  let oldAt = 0;
  let newAt = 0;
  for (const anchor of anchors) {
    for (const [kind, count] of myers(oldIds, oldAt, anchor.i, newIds, newAt, anchor.j)) {
      appendRun(runs, kind, count);
    }
    appendRun(runs, 'K', 1);
    oldAt = anchor.i + 1;
    newAt = anchor.j + 1;
  }
  for (const [kind, count] of myers(oldIds, oldAt, oldIds.length, newIds, newAt, newIds.length)) {
    appendRun(runs, kind, count);
  }
  return runs;
}

function collectChanges(runs) {
  const changes = [];
  let oldAt = 0;
  let newAt = 0;
  for (let r = 0; r < runs.length;) {
    const [kind, count] = runs[r];
    if (kind === 'K') {
      oldAt += count;
      newAt += count;
      r++;
      continue;
    }
    const change = { o: oldAt, p: newAt, dels: 0, ins: 0 };
    while (r < runs.length && runs[r][0] !== 'K') {
      const [edit, length] = runs[r++];
      if (edit === 'D') {
        change.dels += length;
        oldAt += length;
      } else {
        change.ins += length;
        newAt += length;
      }
    }
    changes.push(change);
  }
  return changes;
}

function appendBodyLine(output, marker, lines, index) {
  output.push(marker, lines.parts[index]);
  if (lineHasNewline(lines, index)) output.push('\n');
  else output.push('\n%\n');
}

function buildPatch(oldLines, newLines, runs) {
  const changes = collectChanges(runs);
  let deleted = 0;
  let inserted = 0;
  let hunkCount = 0;
  for (const change of changes) {
    deleted += change.dels;
    inserted += change.ins;
  }
  for (let start = 0; start < changes.length; hunkCount++) {
    let end = start + 1;
    while (end < changes.length &&
           changes[end].o - (changes[end - 1].o + changes[end - 1].dels) <= 6) end++;
    start = end;
  }

  const output = [
    'makefun-diff/1 old=', String(oldLines.count), ' new=', String(newLines.count),
    ' hunks=', String(hunkCount), ' deleted=', String(deleted), ' inserted=', String(inserted), '\n'
  ];
  if (changes.length === 0) return output.join('');

  let groupStart = 0;
  while (groupStart < changes.length) {
    let groupEnd = groupStart + 1;
    while (groupEnd < changes.length &&
           changes[groupEnd].o - (changes[groupEnd - 1].o + changes[groupEnd - 1].dels) <= 6) groupEnd++;

    const first = changes[groupStart];
    const last = changes[groupEnd - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, oldLines.count - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    output.push('@ ', String(oldStart + 1), ' ', String(oldEnd - oldStart), ' ',
      String(newStart + 1), ' ', String(newEnd - newStart), '\n');

    let oldAt = oldStart;
    let newAt = newStart;
    for (let c = groupStart; c < groupEnd; c++) {
      const change = changes[c];
      while (oldAt < change.o) {
        appendBodyLine(output, '=', oldLines, oldAt++);
        newAt++;
      }
      for (let i = 0; i < change.dels; i++) appendBodyLine(output, '-', oldLines, oldAt++);
      for (let i = 0; i < change.ins; i++) appendBodyLine(output, '+', newLines, newAt++);
    }
    while (oldAt < oldEnd) {
      appendBodyLine(output, '=', oldLines, oldAt++);
      newAt++;
    }
    groupStart = groupEnd;
  }
  return output.join('');
}

export function run(input) {
  const oldLines = splitLines(input.old);
  const newLines = splitLines(input.new);
  let prefix = 0;
  while (prefix < oldLines.count && prefix < newLines.count &&
         equalLine(oldLines, prefix, newLines, prefix)) prefix++;
  let suffix = 0;
  while (suffix < oldLines.count - prefix && suffix < newLines.count - prefix &&
         equalLine(oldLines, oldLines.count - suffix - 1, newLines, newLines.count - suffix - 1)) suffix++;

  const oldMiddleEnd = oldLines.count - suffix;
  const newMiddleEnd = newLines.count - suffix;
  const { oldIds, newIds } = internMiddle(oldLines, prefix, oldMiddleEnd, newLines, prefix, newMiddleEnd);
  const found = findAnchors(oldIds, newIds);
  const anchors = guardAnchors(found, oldIds, newIds, prefix, oldLines.count, newLines.count, suffix);
  const middleRuns = anchoredRuns(oldIds, newIds, anchors);
  const runs = [];
  appendRun(runs, 'K', prefix);
  for (const [kind, count] of middleRuns) appendRun(runs, kind, count);
  appendRun(runs, 'K', suffix);
  return buildPatch(oldLines, newLines, runs);
}
