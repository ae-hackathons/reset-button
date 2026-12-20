'use strict';
// Bit i represents state i. The interactive machine uses 2 to 12 states.
function move(n, s, letter) {
  const last = 1 << (n - 1);
  if (letter === 'A') return ((s << 1) & (2 * last - 1)) | (s >> (n - 1));
  if (letter === 'B') return (s & (last - 1)) | (s >> (n - 1));
  throw Error('Unknown letter');
}
function shortest(n, start) {
  if (!start) throw Error('Choose a nonempty start');
  const q = [start], seen = new Map([[start, '']]);
  for (let i=0; i<q.length; i++) {
    const s = q[i], path = seen.get(s);
    if ((s & (s-1)) === 0) return path;
    for (const a of ['A','B']) {
      const t = move(n,s,a);
      if (!seen.has(t)) { seen.set(t,path+a); q.push(t); }
    }
  }
  throw Error('No reset');
}
if (typeof module !== 'undefined') module.exports = {move,shortest};
