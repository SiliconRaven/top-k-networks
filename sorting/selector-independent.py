"""Can all test masks be supported on k fixed output positions?"""
from functools import cache
from itertools import combinations


def feasible(rows, k, budget, limit=2_000_000):
    rows = tuple(sorted(set(rows)))
    if not rows or k < 1 or budget < 0 or limit < 1:
        raise ValueError("invalid instance")
    if any(x < 0 or x.bit_count() > k for x in rows):
        raise ValueError("test masks must have weight 0 through k")
    columns = [sum(1 << j for j, x in enumerate(rows) if x & (1 << i))
               for i in range(max(rows).bit_length())]
    examined = 0

    @cache
    def visit(wires, left):
        nonlocal examined
        examined += 1
        if examined > limit:
            raise RuntimeError("limit reached; unresolved")
        if len(wires) <= k:
            return True
        if len(wires) > k + left:
            return False
        for i, j in combinations(range(len(wires)), 2):
            a, b = wires[i], wires[j]
            low, high = a & b, a | b
            if low in (a, b):
                continue
            remain = list(wires)
            remain[j] = high
            if low:
                remain[i] = low
            else:
                remain.pop(i)
            if visit(tuple(sorted(remain)), left - 1):
                return True
        return False

    try:
        return visit(tuple(sorted(x for x in columns if x)), budget), examined
    finally:
        visit.cache_clear()


def basic(colors):
    return [15, 23, 39] + [
        (8 << i) | (8 << j) | (1 << colors[i]) | (1 << colors[j])
        for i,j in combinations(range(3), 2)]


if __name__ == "__main__":
    for colors, extra, budget, expected in [
        ("000", [], 4, True),
        ("001", [], 4, True),
        ("000", [], 3, False),
        ("001", [], 3, False),
        ("012", [], 4, False),
        ("000", [27, 29, 43, 45], 4, False),
        ("001", [27, 29], 4, False),
        ("001", [45, 53], 4, False),
        ("000", [71, 75, 83, 99], 5, False),
        ("001", [71, 75, 83, 99], 5, False),
        ("001", [71, 77, 85], 5, False),
    ]:
        rows = basic(list(map(int, colors))) + extra
        found, states = feasible(rows, 4, budget)
        if found != expected:
            raise RuntimeError((rows, budget, found, states))
        print(colors, extra, budget, "SAT" if found else "UNSAT", states)

    # Four singleton wires and two doubles. No constraint on singleton images.
    same = [15, 49, 29, 27, 23, 45, 43, 39]
    distinct = [15, 51, 29, 27, 23, 46, 43, 39]
    for rows, budget in [(distinct, 5), (same, 4), (same + [51, 53, 57], 5),
                         (same + [71, 75, 83, 99], 6)]:
        found, states = feasible(rows, 4, budget)
        if found:
            raise RuntimeError((rows, budget, states))
        print(rows, budget, "UNSAT", states)
