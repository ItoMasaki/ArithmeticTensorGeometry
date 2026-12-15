"""Independent finite checks of simultaneous prices and monotone extensions."""
from itertools import product
from math import prod
import unittest


def widths(cuts):
    # Supports use the three low bits. A complement reverses the cut.
    return [sum(m for c, m in cuts if c & s and s & ~c) for s in range(8)]


def prices(w):
    # Compare 2^(price/delta) exactly for these menus. If delta = 0
    # use actual prices, with the maximum branch convention.
    delta = w[7]

    def rate(a):
        assert a % delta == 0
        return 2**(a // delta)

    def target(*labels):
        a = sum(w[s] * t for s, t in labels)
        return rate(a) if delta else a

    def supply(k, *branches):
        costs = [w[s] * x for s, x in branches]
        return 2**k * sum(map(rate, costs)) if delta else max(costs) + k * delta

    return (target(), target((7, 1)), target((7, 1), (3, 1), (3, 1)),
            supply(1, (3, 2)), supply(0, (3, 2), (3, 2)),
            supply(0, (0, 3), (3, 2), (4, 2), (3, 2)), target((7, 3)))


class ThreeFlatTests(unittest.TestCase):
    def test_cross_family_selections(self):
        # A global bit and two bits shared by sites 0,1. Pack the pair
        # of bits into one reading. Site 2 sees the global bit alone.
        def entry(rows):
            return (len({(z, b) for z, b, _ in rows}) == 1 and
                    len({v for _, _, v in rows if v is not None}) <= 1)

        pair = list(product(range(2), repeat=3))
        for rows in product(pair, pair, ((0, None, None), (1, None, None))):
            tags, high, low = zip(*rows)
            target = len(set(tags)) == 1 and rows[0][1:] == rows[1][1:]
            payload = (2 * high[0] + low[0], 2 * high[1] + low[1], None)
            # The first two row maps are bijections. The third selects
            # branches 1 and 3, skipping an empty and a private branch.
            for tag, branch in ((tags, (0,)*3), ((0,)*3, tags),
                                ((0,)*3, tuple(1 + 2*z for z in tags))):
                self.assertEqual(entry(list(zip(tag, branch, payload))), target)

    def test_width_and_presentation_independence(self):
        cuts = ((1, 1), (2, 1), (4, 2))
        folded = ((6, 1), (5, 1), (3, 1), (4, 1))
        self.assertEqual(widths(cuts), widths(folded))
        for p in (cuts, folded):
            self.assertEqual(prices(widths(p)), (1, 2, 4, 4, 4, 6, 8))
        self.assertEqual(prices(widths(())), (0,)*7)

    def test_extremes_on_a_finite_preorder(self):
        # The abstract preorder stipulates two equivalent presentations
        # at level 2. We enumerate all compatible integer valuations.
        level = (0, 1, 2, 2, 3, 4, 5, 6)
        indices = range(len(level))
        order = [(i, j) for i, j in product(indices, repeat=2) if level[i] <= level[j]]
        floor, small, split, tagged, _, larger, top = prices(widths(((1, 1), (2, 1), (4, 2))))
        fixed = {1: small, 7: top}
        all_prices = {**fixed, 2: split, 3: tagged, 6: larger}

        def bounds(known):
            lower = [max([floor] + [v for j, v in known.items() if (j, i) in order])
                     for i in indices]
            upper = [min(v for j, v in known.items() if (i, j) in order) for i in indices]
            return lower, upper

        lo, hi = bounds(all_prices)
        self.assertEqual(lo, [1, 2, 4, 4, 4, 4, 6, 8])
        self.assertEqual(hi, [2, 2, 4, 4, 6, 6, 6, 8])
        fixed_lo, fixed_hi = bounds(fixed)
        self.assertLess(fixed_lo[4], lo[4])
        self.assertLess(hi[4], fixed_hi[4])
        # Check both extremal maps against every admissible completion
        # on the integer grid, including the point with no lower price.
        completions = []
        for free in product(range(floor, top + 1), repeat=3):
            values = {**all_prices, **dict(zip((0, 4, 5), free))}
            if all(values[i] <= values[j] for i, j in order):
                completions.append([values[i] for i in indices])
        self.assertIn(lo, completions)
        self.assertIn(hi, completions)
        for h in completions:
            self.assertTrue(all(lo[i] <= h[i] <= hi[i] for i in indices))
        for i in indices:
            for r in range(lo[i], hi[i] + 1):
                h = [max(a, min(r, b)) for a, b in zip(lo, hi)]
                self.assertIn(h, completions)
                self.assertEqual(h[i], r)

    def test_diagonal_supply_cover(self):
        # Each diagonal branch reproduces one entry. The unused
        # branch keeps the supply nonempty if an axis has size zero.
        for shape in ((2, 3, 2), (3,), (1, 0, 2)):
            keys = list(product(*(range(d) for d in shape)))
            entries = {u: i - 4 for i, u in enumerate(keys)}
            branches = [None] + keys

            def factor(i, x, label):
                if label is None or label[i] != x:
                    return 0
                return entries[label] if i == 0 else 1

            self.assertTrue(branches)
            for u in keys:
                actual = sum(prod(factor(i, x, label) for i, x in enumerate(u))
                             for label in branches)
                self.assertEqual(actual, entries[u])
