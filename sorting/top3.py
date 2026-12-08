"""Minimum-size ordered top-three comparator network. No dependencies."""

import argparse
from itertools import combinations


def top3(n):
    if n < 3:
        raise ValueError("n must be at least 3")
    layers = []
    ready = [0] * n

    def compare(i, j):
        i, j = sorted((i, j))
        level = max(ready[i], ready[j])
        if level == len(layers):
            layers.append([])
        layers[level].append((i, j))
        ready[i] = ready[j] = level + 1
        return i, j

    def tournament(wires):
        rounds = []
        while len(wires) > 1:
            winners, losers = [], []
            for i in range(0, len(wires) - 1, 2):
                low, high = compare(wires[i], wires[i + 1])
                winners.append(high)
                losers.append(low)
            if len(wires) % 2:
                winners.append(wires[-1])
            rounds.append(losers)
            wires = winners
        return wires[0], rounds

    first, rounds = tournament(list(range(n)))
    leaders = [tournament(r)[0] for r in rounds]
    second, losses = tournament(leaders)
    third, _ = tournament([wire for round_ in losses for wire in round_])
    assert (first, second, third) == (n - 1, n - 2, n - 3)
    assert sum(map(len, layers)) == 2 * n - 5 + (n - 1).bit_length()
    return layers


def check(n, layers):
    # Every larger Boolean mask dominates a 3-set, so monotonicity suffices.
    for layer in layers:
        ends = [v for p in layer for v in p]
        assert len(ends) == len(set(ends))
    counts = 0
    for k in range(4):
        for indices in combinations(range(n), k):
            mask = sum(1 << u for u in indices)
            for layer in layers:
                for i, j in layer:
                    if (mask >> i) & ~(mask >> j) & 1:
                        mask ^= (1 << i) | (1 << j)
            assert mask == ((1 << k) - 1) << (n - k)
            counts += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=14)
    n = parser.parse_args().n
    layers = top3(n)
    print(n, sum(map(len, layers)), len(layers), check(n, layers))
    for layer in layers:
        print(layer)
