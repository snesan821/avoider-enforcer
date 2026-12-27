"""Small boards of the Avoider-Enforcer game, solved by trying every legal move.

Needs Python 3.9 or later and nothing else. In solve, True means that Enforcer
wins. These are tests of the paper and not part of its proof.
"""
from functools import cache
from itertools import combinations


def solve(n, edges, last=True):
    full = (1 << n) - 1
    goals = [sum(1 << i for i in e) for e in edges]

    @cache
    def win(avoider, free):
        if any(g & avoider == g for g in goals):
            return True
        if free == 0:
            return False
        enforcer = (bin(free).count("1") % 2 == 1) == last
        return (any if enforcer else all)(
            win(avoider if enforcer else avoider | bit, free ^ bit)
            for bit in (1 << i for i in range(n)) if free & bit
        )

    answer = win(0, full)
    win.cache_clear()
    return answer


def check(n, edges, degree, expected):
    edges = list(map(frozenset, edges))
    assert len(edges) == len(set(edges))
    assert all(e <= set(range(n)) and len(e) <= 3 for e in edges)
    assert all(len(e & f) <= 1 for e, f in combinations(edges, 2))
    assert min(sum(i in e for e in edges) for i in range(n)) == degree
    result = solve(n, edges)
    print(n, len(edges), degree, "Enforcer" if result else "Avoider")
    assert result == expected


def cyclic(n, bases):
    return [tuple((a + i) % n for a in b) for b in bases for i in range(n)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    # Empty edge, last player, and the difference between one and two singletons.
    assert solve(0, [()]) and not solve(0, [])
    for n in range(1, 7):
        assert not solve(n, [(0,)])
        assert solve(n, [(0,)], last=False)
        if n > 1:
            assert solve(n, [(0,), (1,)])
    # At weight equal to order, a perfect matching is avoidable.
    # Replacing the matching by two pairs sharing a vertex changes the outcome.
    assert not solve(4, [(0, 1), (2, 3)], last=False)
    assert solve(4, [(0, 1), (1, 2)], last=False)
    print("vertices edges minimum-degree last-player-game-winner")
    prism = [(0, 2, 3), (0, 4, 5), (1, 2, 4), (1, 3, 5)]
    check(13, prism + [tuple(x + 6 for x in t) for t in prism]
          + [(i, i + 6, 12) for i in range(6)], 3, False)
    # The Fano plane, a smaller example at degree three (Section 6).
    check(7, prism + [(0, 1, 6), (2, 5, 6), (3, 4, 6)], 3, False)
    # Lemma 3 fails at excess five. On a cycle of five pairs Avoider wins.
    check(5, [(i, (i + 1) % 5) for i in range(5)], 2, False)
    # Affine plane of order three, the order-13 Steiner system, and deletions.
    plane = [t for t in combinations(range(9), 3)
             if all(sum(x // d % 3 for x in t) % 3 == 0 for d in (1, 3))]
    check(9, plane, 4, True)
    # The seven-point case in Section 4 after a round on the affine plane.
    # Fix Enforcer's move at 0 and try every legal reply.
    for reply in range(1, 9):
        free = [v for v in range(1, 9) if v != reply]
        residual = [tuple(free.index(v) for v in e if v != reply)
                    for e in plane if 0 not in e]
        pairs = [e for e in residual if len(e) == 2]
        assert len(pairs) == 3 and len(set().union(*pairs)) == 6
        assert sum(2 ** (3 - len(e)) for e in residual) == 11
        assert all(sum(v in e for e in residual) == 3 for v in range(7))
        assert solve(7, residual)
    sts = cyclic(13, [(0, 1, 4), (0, 2, 7)])
    check(13, sts, 6, True)
    for n in (12, 11):
        check(n, [e for e in sts if max(e) < n], n - 7, True)
    for n in range(5, 9):
        check(n, combinations(range(n), 2), n - 1, True)
    # A singleton as well as pairs and triples in the initial board.
    check(9, plane + [(0,)], 4, True)
    check(9, [e for e in plane if e != (0, 1, 2)] + [(0, 1), (0, 2), (1, 2)], 4, True)
    print("All checks passed.")
