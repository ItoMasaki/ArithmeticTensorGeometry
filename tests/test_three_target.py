"""Exact finite checks for the three-site target comparison."""
from fractions import Fraction
from itertools import product
from math import prod
import unittest


# Sets of sites are bit masks. A label is a pair (support, bits).
SITES = (1, 2, 4)


def crosses(cut, support):
    return bool(support & cut and support & ~cut)


def direction(cut):
    return cut if cut in SITES else 7 ^ cut


def shared(site, support):
    return bool(site & support and support.bit_count() >= 2)


class ThreeTargetTests(unittest.TestCase):
    def test_singleton_directions(self):
        for cut in range(1, 7):
            site = direction(cut)
            self.assertIn(site, SITES)
            for support in range(8):
                self.assertEqual(crosses(cut, support), shared(site, support))
        # A balanced four-site cut has no such direction.
        for site in (1, 2, 4, 8):
            self.assertTrue(any(crosses(0b0011, s) != shared(site, s) for s in range(16)))

    def check_cost(self, cuts, target, supply, k, m, n, height=3):
        # Integer masses represent rational probabilities after
        # division by delta. Both orientations may carry mass.
        def width(s):
            return sum(weight for c, weight in cuts if crosses(c, s))

        delta = width(7)
        price = sum(t * width(s) for s, t in target)
        rates = [x * width(s) for s, x in supply]
        if delta == 0:
            # At zero scale sumPrice uses the maximum branch value.
            self.assertEqual((price, max(rates) + k * delta), (0, 0))
            return
        total_bits = sum(t for _, t in target)
        missing = {c: sum(t for s, t in target if not crosses(c, s))
                   for c, weight in cuts if weight > 0}
        dims, budget = {}, {}
        for i in SITES:
            dims[i] = prod(2**t for s, t in target if shared(i, s)) ** m
            # A private label enlarges the input axis but contributes no slice cost.
            axis = 2**k * sum(2**x if i & s else 1 for s, x in supply)
            budget[i] = (axis**n - 1).bit_length()

        counts = dict.fromkeys(SITES, 0)
        total = loss = Fraction(0)
        for word in product(range(len(supply)), repeat=n):
            labels = [supply[j] for j in word]

            def exponent(c):
                return m * missing[c] + n * k + sum(x for s, x in labels if crosses(c, s))

            cut = min(missing, key=exponent)
            i = direction(cut)
            count = prod(2**k * (2**x if shared(i, s) else 1) for s, x in labels)
            normalized = Fraction(count, dims[i])
            self.assertEqual(normalized, Fraction(2**exponent(cut), 2**(m * total_bits)))
            # Clear the denominator of the weighted exponent before comparing.
            self.assertLessEqual(normalized**delta * 2**(m * price),
                                 2**(delta * n * k + sum(rates[j] for j in word)))
            counts[i] += count
            total += normalized
            loss += normalized * (2 * (height + budget[i]) + (dims[i] - 1).bit_length() + 1)

        self.assertEqual(total, sum(Fraction(counts[i], dims[i]) for i in SITES))
        penalty = 2 * (height + max(budget.values())) + m * total_bits + 1
        self.assertLessEqual(loss, penalty * total)
        # When the branch exponents are integral we can also evaluate
        # the entire sum inside quoteSupply exactly, even for fractional target rates.
        if all(r % delta == 0 for r in rates):
            quote_base = 2**k * sum(2**(r // delta) for r in rates)
            self.assertLessEqual(total**delta * 2**(m * price), quote_base**(n * delta))
        return total

    def test_arbitrary_supports_and_powers(self):
        # All eight supports, repeated labels, unequal target and supply menus.
        target = tuple(zip(range(8), (4, 2, 0, 1, 3, 2, 1, 3))) + ((3, 2),)
        supply = ((7, 3), (3, 2), (0, 5), (1, 4), (6, 1), (5, 0), (3, 1))
        weights = ((1, 2), (3, 3), (5, 1), (6, 1))
        for cuts in (weights, ((3, 1),)):
            # In the second configuration even the pair 0b011 has width zero.
            for k, (m, n) in product((0, 2), ((0, 1), (2, 0), (1, 3), (3, 2))):
                with self.subTest(cuts=cuts, k=k, m=m, n=n):
                    self.check_cost(cuts, target, supply, k, m, n)
        # Scale the branch bits by the mass to check the aggregate bound
        # with all three directions active and unequal cut weights.
        scaled = tuple((s, 7 * x) for s, x in supply)
        self.check_cost(weights, target, scaled, k=1, m=3, n=2)

    def test_full_support_equality(self):
        cuts = ((3, 2), (5, 1), (6, 4))
        # The selector contributes two bits to a three-bit full-set label.
        total = self.check_cost(cuts, ((7, 5),), ((7, 3),), k=2, m=3, n=3)
        self.assertEqual(total, 1)

    def test_zero_scale(self):
        cuts = tuple((c, 0) for c in range(1, 7))
        target = tuple((s, s + 1) for s in range(8))
        supply = tuple((s, 8 - s) for s in range(8))
        self.check_cost(cuts, target, supply, k=5, m=1, n=1)

    def test_wordwise_choice_is_necessary(self):
        cuts = ((1, 1), (5, 1), (4, 1))
        target = ((3, 2), (6, 1), (5, 1))
        supply = ((3, 6), (6, 6), (5, 6))
        total = self.check_cost(cuts, target, supply, k=1, m=2, n=1)
        self.assertEqual(total, Fraction(3, 16))
        # Any fixed direction costs at least 2*(64+64+1)/8^2,
        # exceeding the bound 96 / 2^(16/3) satisfied by the wordwise choice.
        for i in SITES:
            dim = prod(2**t for s, t in target if shared(i, s)) ** 2
            count = 2 * sum(2**x if shared(i, s) else 1 for s, x in supply)
            self.assertGreater(Fraction(count, dim)**3 * 2**16, 96**3)

    def test_isosceles_obstruction(self):
        edges = (3, 6, 5)
        target = tuple((s, 5) for s in edges)
        supply = tuple(zip(edges, (8, 8, 12)))
        # Each line has a spanning edge. At equilateral widths the
        # 12-bit branch alone pays the demand after adding the selector.
        self.assertTrue(all(x + 2 >= 2 * 5 for _, x in supply))
        self.assertEqual(12 + 2 * Fraction(3, 2), 3 * 5)
        cuts = ((1, 1), (2, 2), (4, 1))
        # Widths (3,3,2), scale 4. All branch exponents are six.
        # The per-copy normalized cost is at most (4 * 192 / 1024)^n.
        for n in range(1, 5):
            total = self.check_cost(cuts, target, supply, k=2, m=n, n=n)
            self.assertLessEqual(total, Fraction(3, 4)**n)
            if n == 1:
                self.assertEqual(total, Fraction(3, 256))
