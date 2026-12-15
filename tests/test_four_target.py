"""Exact finite checks for four-site target prices and the mixed rank bound."""
from fractions import Fraction
from itertools import product
from math import prod
import unittest

from arithmetic_tensor_geometry import SharedIndex, SharedProduct


# Bit masks for the four singleton cuts and the three balanced directions.
SITES = (1, 2, 4, 8)
BALANCED = (3, 5, 9)


def crosses(cut, support):
    return bool(cut & support and ~cut & support)


def width(cuts, support):
    return sum(w for c, w in cuts if crosses(c, support))


def bits(cut, labels):
    return sum(t for s, t in labels if crosses(cut, s))


class FourTargetTests(unittest.TestCase):
    def test_disjoint_minors(self):
        # The first two labels stay inside 01 and 23 respectively.
        # The last two cross 01|23, one of them with three readers.
        labels = [SharedIndex(s, 2) for s in ((0, 1), (2, 3), (0, 2), (1, 2, 3))]
        demand = SharedProduct(((0, 0), (0, 1), (1, 1), (1, 0)), labels)
        tensor = demand.dense()
        side = demand.cut_rank((0, 1))
        self.assertEqual(side, 4)
        seen = set()
        for a, b, i, j in product(range(2), range(2), range(side), range(side)):
            key = (2*a + i//2, 2*a + i%2, 4*b + j, 2*b + j%2)
            self.assertNotIn(key, seen)
            seen.add(key)
            self.assertEqual(tensor[key], int(i == j))
        self.assertEqual(len(seen), 4 * side**2)
        self.assertEqual(tensor.sum(), 4 * side)

    def test_merge_balanced_directions(self):
        cuts = tuple((c, c % 4 + 1) for c in range(1, 15))
        for balanced in BALANCED:
            merged = [(balanced if c.bit_count() == 2 else c, w) for c, w in cuts]
            for s in range(16):
                if s.bit_count() != 2:
                    self.assertEqual(width(cuts, s), width(merged, s))
            # A pair on the retained side loses the other two directions.
            self.assertGreater(width(cuts, balanced), width(merged, balanced))

    def check_words(self, cuts, target, supply, k, m, n):
        delta = width(cuts, 15)
        price = sum(t * width(cuts, s) for s, t in target)
        rates = [x * width(cuts, s) for s, x in supply]
        if not delta:
            self.assertEqual((price, max(rates) + k * delta), (0, 0))
            return
        directions = {c if c in SITES + BALANCED else 15 ^ c for c, w in cuts if w}
        self.assertLessEqual(len(directions.intersection(BALANCED)), 1)
        dims = {c: 2**(m * bits(c, target)) for c in directions}
        counts = dict.fromkeys(directions, 0)
        total = Fraction()
        for word in product(range(len(supply)), repeat=n):
            blocks = {c: 2**(n*k + bits(c, (supply[j] for j in word))) for c in directions}
            cut = min(directions, key=lambda c: Fraction(blocks[c], dims[c]))
            counts[cut] += blocks[cut]
            normalized = Fraction(blocks[cut], dims[cut])
            # Clear the common denominator of the weighted exponents.
            self.assertLessEqual(normalized**delta * 2**(m*price),
                                 2**(delta*n*k + sum(rates[j] for j in word)))
            total += normalized
        self.assertEqual(total, sum(Fraction(counts[c], dims[c]) for c in directions))
        if all(r % delta == 0 for r in rates):
            base = 2**k * sum(2**(r // delta) for r in rates)
            self.assertLessEqual(total**delta * 2**(m*price), base**(n*delta))
        return total

    def test_prices_and_powers(self):
        target = tuple((s, s % 4) for s in range(16)) + ((3, 2),)
        supply = ((3, 4), (5, 3), (15, 1), (8, 2), (0, 5), (7, 0))
        for balanced in BALANCED:
            cuts = tuple((c, 1) for c in SITES + (balanced,)) + ((15 ^ balanced, 3), (14, 2))
            for k, (m, n) in product((0, 1), ((0, 2), (2, 0), (1, 3), (3, 2))):
                self.check_words(cuts, target, supply, k, m, n)
            scaled = tuple((s, 10*x) for s, x in supply)
            self.check_words(cuts, target, scaled, k=2, m=2, n=2)
            self.assertEqual(self.check_words(cuts, ((15, 5),), ((15, 3),), 2, 3, 3), 1)
        self.check_words(((3, 0), (7, 0)), target, supply, k=1, m=2, n=3)

    def test_balanced_cut_separates_six_edge_menu(self):
        # No single cut rules out this comparison. Even a mixture of
        # singletons is covered by the more expensive internal edge.
        edges = (3, 12, 5, 9, 6, 10)
        supply = tuple(zip(edges, (24, 24, 16, 16, 16, 16)))
        target = tuple((s, 4) for s in edges)
        for c in SITES + BALANCED:
            self.assertLessEqual(2**bits(c, target),
                                 sum(2**x if crosses(c, s) else 1 for s, x in supply))
        cuts = tuple((c, 1) for c in SITES + (3,))
        demand = sum(t * width(cuts, s) for s, t in target)
        self.assertEqual(demand, 64)
        self.assertEqual([x * width(cuts, s) for s, x in supply], [48]*6)
        self.assertLess(6**width(cuts, 15), 2**(demand - 48))

    def test_all_five_directions_needed(self):
        # Each triple is cheapest on its omitted site. For 01 the balanced
        # cut avoids the branch and sees both 11-bit crossing demands.
        cuts = tuple((c, 1) for c in SITES + (3,))
        target = ((5, 11), (10, 11))
        supply = tuple((s, 25) for s in (7, 11, 13, 14, 3))
        total = self.check_words(cuts, target, supply, k=0, m=1, n=1)
        self.assertEqual(total, Fraction(4, 2**11) + Fraction(1, 2**22))
        for c, _ in cuts:
            fixed = sum(2**x if crosses(c, s) else 1 for s, x in supply)
            self.assertGreater(fixed, 2**bits(c, target))

        # Above precision 2b, even one height-zero copy is ruled out.
        keys = prod(sum(2**x if s & i else 1 for s, x in supply) for i in SITES)
        h = (keys - 1).bit_length()
        b = 4 * sum(t for _, t in target)
        penalty = 2*(h+b) + b + 1
        self.assertEqual((h, 2*b+1), (108, 177))
        self.assertLess(penalty * total, 1)
        for missing, _ in cuts:
            fewer = tuple((c, w) for c, w in cuts if c != missing)
            weaker = self.check_words(fewer, target, supply, k=0, m=1, n=1)
            self.assertGreaterEqual(penalty * weaker, 1)


class CrossingSquareTests(unittest.TestCase):
    def test_signed_permutation_identity(self):
        # Each row has just one nonzero column. Compose the two rows
        # directly, including cancellation at off-diagonal entries.
        def step(i, row):
            odd = (row & ((1 << i) - 1)).bit_count() % 2
            return row ^ (1 << i), -1 if odd else 1

        def pair(i, j, row):
            middle, first = step(i, row)
            column, second = step(j, middle)
            return column, first * second

        for indices, rows in (
            (range(5), range(32)),
            ((0, 8, 255, 511), (0, 1, 2**511, 2**512 - 1)),
        ):
            for i, j, row in product(indices, indices, rows):
                col, a = pair(i, j, row)
                other, b = pair(j, i, row)
                self.assertEqual(col, other)
                self.assertEqual(a + b, 2 * int(i == j))
                if i == j:
                    self.assertEqual(col, row)

    def test_selector_batch_rounding(self):
        # The two networks use directions 01,03,23 and 12,23,03.
        # A batch with zero load may still occupy one slot.
        loads = (512, 512, 9)
        capacity = 1034
        for n in (6 * capacity, 6 * capacity + 1):
            for zeros in range(n + 1):
                sizes = [count * b for count in (zeros, n - zeros) for b in loads]
                slots = [size // capacity + 1 for size in sizes]
                self.assertLessEqual(sum(slots), n)
                self.assertTrue(all(k * capacity >= size for k, size in zip(slots, sizes)))

    def test_hamming_price_gap(self):
        cuts = ((3, 1), (9, 1))
        sides, diagonals = (3, 9, 6, 12), (5, 10)
        delta = width(cuts, 15)
        self.assertEqual(delta, 2)
        self.assertEqual([width(cuts, s) for s in sides + diagonals], [1]*4 + [2]*2)
        demand = sum(width(cuts, s) * t for s, t in zip(diagonals, (9, 512)))
        self.assertEqual(demand, 1042)
        # Compare exponentials exactly. Each inactive diagonal branch
        # still contributes one and the one-bit selector doubles the sum.
        terms = [2**(1034 * width(cuts, s) // delta) for s in sides] + [1, 1]
        supply_base = 2 * sum(terms)
        self.assertLess(2**1040, supply_base**delta)
        self.assertLess(supply_base**delta, 2**demand)
        self.assertLessEqual(2**demand, supply_base**(2*delta))
