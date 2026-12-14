"""Small exact model of a shared history and two local linear maps."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import unittest


def subsets(s):
    for k in range(len(s)+1):
        yield from map(frozenset, combinations(sorted(s), k))


# A = Z - N, with zero digits at some keys. Each signed plane has two factors.
PLANES = ((3, (1, 0), (1, -1)), (-2, (-1, 1), (1, 1)))
PENDING = (-2, (1, -1), (1, 1))
KEYS = list(product(range(2), repeat=3))


def group(s, negative):
    for labels in product(range(len(PLANES)), repeat=len(s)):
        parts = tuple(zip(sorted(s), labels))
        yield sum(PLANES[j][0] for _, j in parts), (-1)**negative, parts


def walk(s, d, history):
    if len(s) <= 1:
        yield "keep", d, s, history
    elif d < 2:
        yield "small", d, s, history
    else:
        # r = 1. The empty negative subset gives an integral Z word.
        yield "lattice", d, s, history
        for t in subsets(s):
            if t:
                for q in subsets(s-t):
                    for e, sign, parts in group(t | q, len(t)):
                        yield from walk(s-t-q, d+e, history+((t, q, sign, parts),))


def schedule():
    positions = frozenset(range(3))
    for t in subsets(positions):
        for e, sign, parts in group(t, 0):
            yield from walk(positions-t, e, ((frozenset(), t, sign, parts),))


def local(record, key, party):
    kind, d, pending, history = record
    factor = Q(2)**d if party == 0 else Q(1)
    for _, _, sign, parts in history:
        if party == 0:
            factor *= sign
        for i, j in parts:
            factor *= PLANES[j][1+party][key[i]]
    for i in pending:
        e, a, b = PLANES[0] if kind == "lattice" else PENDING
        factor *= Q(2)**e * a[key[i]] if party == 0 else b[key[i]]
    return factor


class SharedTests(unittest.TestCase):
    def test_disjoint_and_terminating(self):
        paths = list(schedule())
        self.assertEqual({p[0] for p in paths}, {"small", "lattice", "keep"})
        self.assertTrue(any(len(p[3]) > 1 for p in paths))
        for kind, d, pending, steps in paths:
            rest = frozenset(range(3))
            for j, (t, q, _, parts) in enumerate(steps):
                self.assertTrue(t.isdisjoint(q))
                self.assertTrue(t | q <= rest)
                self.assertEqual({i for i, _ in parts}, t | q)
                if j:
                    self.assertTrue(t)
                rest -= t | q
            self.assertEqual(pending, rest)
            if kind == "keep":
                self.assertLessEqual(len(rest), 1)
            elif kind == "lattice":
                self.assertGreaterEqual(d, 2)

    def test_one_pair_of_maps_for_all_64_outputs(self):
        paths = list(schedule())
        # Each row depends only on the corresponding party's key.
        left, right = [
            {x: [local(p, x, party) for p in paths] for x in KEYS}
            for party in (0, 1)
        ]
        for x, y in product(KEYS, repeat=2):
            exact = prod(8*(1-i)*(-1)**j for i, j in zip(x, y))
            terms = [u*v for u, v in zip(left[x], right[y])]
            totals = {kind: sum(v for p, v in zip(paths, terms) if p[0] == kind)
                      for kind in ("keep", "lattice", "small")}
            self.assertEqual(totals["lattice"] % 4, 0)
            self.assertEqual(sum(totals.values()), exact)
            self.assertLessEqual(abs(totals["small"]), sum(
                Q(2)**d * Q(1, 4)**len(s) for kind, d, s, _ in paths if kind == "small"))
        self.assertNotEqual([bool(v) for v in left[KEYS[0]]],
                            [bool(v) for v in left[KEYS[-1]]])
