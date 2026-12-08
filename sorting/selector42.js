// Exact finite lemmas for four single and two double lines.
// i<j sends the maximum to j. Any other orientation is absorbed
// by relabelling subsequent wires. No solver or external library.
"use strict";
const edges = [];
for (let i = 0; i < 6; i++)
    for (let j = i + 1; j < 6; j++) edges.push([i, j]);
const bit = i => 1 << i;
function gate(v, [i, j]) {
    return (v & bit(i)) && !(v & bit(j)) ? v ^ bit(i) ^ bit(j) : v;
}
function initial(owner, overlap) {
    // The first four rows mark singleton paths. Row 4 fixes the four targets.
    const rows = [1, 2, 4, 8, 15];
    for (const [i, j] of [[4, 0], [5, owner]])
        for (let k = 0; k < 4; k++)
            if (j !== k) rows.push((15 ^ bit(k)) | bit(i));
    rows.push(bit(0) | bit(owner) | bit(4) | bit(5));
    if (overlap)
        for (let i = 1; i < 4; i++) rows.push(bit(0) | bit(i) | bit(4) | bit(5));
    return rows;
}
function search(owner, overlap) {
    const stats = {shorter: 0, five: 0, touchesOwner: 0, augmented: 0};
    function visit(rows, prefix) {
        const target = rows[4];
        if (new Set(rows.slice(0, 4)).size === 3 && rows.every(v => !(v & ~target))) {
            if (prefix.length < 5) stats.shorter++;
            else stats.five++;
            if (prefix.some(([i, j]) => i === 0 || j === 0)) stats.touchesOwner++;
            for (let j = 1; j < 4; j++) {
                const heavyRows = [1, 2, 3, 4, 5].filter(i => i !== j)
                    .map(i => bit(0) | bit(j) | bit(6) | bit(i));
                for (let k = 0; k <= prefix.length; k++)
                    for (let i = 0; i < 6; i++) {
                        const lift = [...prefix.slice(0, k), [6, i], ...prefix.slice(k)];
                        if (heavyRows.every(v => lift.reduce(gate, v) === target))
                            stats.augmented++;
                    }
            }
        }
        if (prefix.length === 5) return;
        for (const e of edges) visit(rows.map(v => gate(v, e)), [...prefix, e]);
    }
    visit(initial(owner, overlap), []);
    return stats;
}
for (const [owner, overlap, expected] of [[1, false, 0], [0, true, 0], [0, false, 738]]) {
    const stats = search(owner, overlap);
    console.log({owner, overlap, ...stats});
    if (stats.shorter || stats.five !== expected || stats.touchesOwner || stats.augmented)
        throw new Error("Finite lemma failed");
}
