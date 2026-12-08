// Independent forward enumeration using literal test rows; no cache or symmetry filter.
function canPack(rows, w, left) {
  let occupied = 0;
  for (const x of rows) occupied |= x;
  let live = 0;
  for (let t = occupied; t; t &= t - 1) ++live;
  if (live <= 4) return true;
  if (live > 4 + left) return false;
  for (let a = 1; a < (1 << w); a <<= 1) {
    for (let b = 1; b < a; b <<= 1) {
      // Send OR to b. Swapping output names allows the other direction.
      if (!rows.some(x => (x & (a | b)) === a)) continue;
      const next = rows.map(x => (x & (a | b)) === a ? x - a + b : x);
      if (canPack(next, w, left - 1)) return true;
    }
  }
  return false;
}

const sets = {
  x: [15,23,39,25,41,49],
  y: [15,23,39,25,43,51],
  z: [15,23,39,27,45,54],
};
if (!canPack(sets.x,6,4) || !canPack(sets.y,6,4))
  throw Error('Positive control failed');
const cases = [
  ['x',3,[]], ['y',3,[]], ['z',4,[]],
  ['x',4,[27,29,43,45]], ['y',4,[27,29]], ['y',4,[45,53]],
  ['x',5,[71,75,83,99]], ['y',5,[71,75,83,99]], ['y',5,[71,77,85]]
];
for (const [key,budget,extra] of cases) {
  if (canPack(sets[key].concat(extra), budget===5?7:6,budget))
    throw Error('Unexpected solution: '+[key,budget,extra]);
}
console.log('Nine selector obstructions and two positive controls verified.');
