"""Reconstruct and verify a 5-cell all-center-words bound for the unmasked +1 trace."""
from itertools import product


def evolve(x, c, e):
    return ((2 * x + c) ^ (x | (x >> 1) | (e << 4))) & 31


def direct(x, c, e):
    bits = [c] + [(x >> i) & 1 for i in range(5)] + [e]
    return sum((bits[i] ^ (bits[i + 1] | bits[i + 2])) << i for i in range(5))


def run():
    for x, c, e in product(range(32), range(2), range(2)):
        assert evolve(x, c, e) == direct(x, c, e)
    masks = [frozenset(), frozenset(range(32))]
    edges = []
    for m in masks:
        row = []
        for c, b in product(range(2), repeat=2):
            child = frozenset(evolve(x, c, e) for x in m if x % 2 == b for e in range(2))
            if child not in masks:
                masks.append(child)
            row.append(masks.index(child))
        edges.append(row)
    assert len(edges) == len(masks) == 280
    W = [[10000 * (i != 0)] * 16 for i in range(280)]
    for step in range(100):
        Y = [line.copy() for line in W]
        for i, row in enumerate(edges):
            for u in range(16):
                a, b = row[:2] if u < 8 else row[2:]
                v = (u % 8) * 2
                total = max(W[a][j] + W[b][j] for j in (v, v + 1))
                Y[i][u] = max(Y[i][u], (4 * total + 4) // 5)
        if Y == W:
            break
        W = Y
    for i, m in enumerate(masks):
        for window in product(range(2), repeat=5):
            u = sum(2 ** j * x for j, x in enumerate(reversed(window[:4])))
            v = sum(2 ** j * x for j, x in enumerate(reversed(window[1:])))
            assert W[i][u] >= 10000 * bool(m)
            total = 0
            for b in [0, 1]:
                j = edges[i][2 * window[0] + b]
                assert masks[j] == {direct(x, window[0], e)
                                    for x in m for e in (0, 1) if x % 2 == b}
                total += W[j][v]
            assert 4 * total <= 5 * W[i][u]
    assert W[0] == [0] * 16 and max(W[1]) == 54920
    print('280 masks including empty, 4480 weights, 8960 inequalities')
    print('max initial weight 54920, min nonempty weight 10000')


if __name__ == '__main__':
    run()
