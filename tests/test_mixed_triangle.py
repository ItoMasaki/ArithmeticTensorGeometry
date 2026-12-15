"""Exact arithmetic checks for mixed errors, signed slices and triangle powers."""
from fractions import Fraction
from itertools import product
from math import prod
import unittest


EDGES = ({0, 1}, {1, 2}, {2, 0})


def contract(weights, entries):
    return sum(w * x for w, x in zip(weights, entries))


def has_height(value, h):
    return abs(value) <= 2 ** h and (value * 2 ** h).denominator == 1


class MixedTriangleTests(unittest.TestCase):
    def test_simultaneous_errors_after_pinning(self):
        # A private trit at site zero is fixed to zero. Only eight of
        # the 24 raw keys contribute to the signed contraction.
        keys = list(product(range(3), range(2), range(2), range(2)))
        w = [int(t == 0) * (-1) ** (i + j + k) for t, i, j, k in keys]
        n, scale = sum(map(abs, w)), 2 ** 4
        self.assertLess(n, scale)
        self.assertGreater(len(keys), scale)
        x = [int(i == j == k == 0) for t, i, j, k in keys]
        high = [scale * (2 * i - 1) * (j + 1) * (k - 1) for t, i, j, k in keys]
        low = [Fraction((-1) ** (i + j + k), scale) for t, i, j, k in keys]
        y = [a - g - b for a, g, b in zip(x, high, low)]
        g, b = contract(w, high), contract(w, low)
        self.assertNotEqual(g, 0)
        self.assertEqual(g % scale, 0)
        self.assertEqual(b, Fraction(n, scale))
        self.assertEqual(contract(w, x), contract(w, y) + g + b)
        self.assertEqual(contract(w, x), 1)
        self.assertNotEqual(contract(w, y), 0)

    def test_integer_gap(self):
        # For k = scale*z + low, enumerate all feasible integer k and
        # the nearby multiples of scale. A farther multiple cannot fit.
        for q in range(1, 6):
            scale = 2 ** q
            for n in range(1, scale):
                feasible = [(k, z) for k in range(-n, n + 1) for z in range(-2, 3)
                            if abs(k - scale * z) * scale <= n]
                self.assertEqual(feasible, [(0, 0)])

    def test_equality_at_precision_threshold(self):
        # N = 2^q allows the low residual alone to reach one, or the
        # high residual alone to equal the entire integer amplitude.
        for q in range(6):
            n = 2 ** q
            one = [1] + [0] * (n - 1)
            w = [(-1) ** i for i in range(n)]
            low = [Fraction(a, n) for a in w]
            self.assertEqual(contract(w, one), 1)
            self.assertEqual(contract(w, [a - b for a, b in zip(one, low)]), 0)
            high = [n] + [0] * (n - 1)
            self.assertEqual(contract(w, w), n)
            self.assertEqual(contract(w, [a - g for a, g in zip(w, high)]), 0)

    def test_both_errors_at_threshold(self):
        for q in range(1, 7):
            n = 2 ** q
            x = [0] + [1] * (n - 1)
            high = [n] + [0] * (n - 1)
            low = [Fraction(-1, n)] * n
            y = [a - g - b for a, g, b in zip(x, high, low)]
            self.assertEqual(sum(x), n - 1)
            self.assertEqual(sum(high), n)
            self.assertEqual(sum(low), -1)
            self.assertEqual(sum(y), 0)

    def test_signed_word_decomposition(self):
        # Two copies and two tensor factors. Only three of the 64 edge
        # letters have nonzero map entries. Each site sees the whole word
        # and just the letters of the edges incident to it.
        n, copies, height = 2, 2, 1
        letters = (0, 1, 63)
        self.assertEqual([sum(64 if i in edge else 1 for edge in EDGES)
                          for i in range(3)], [129] * 3)
        words = list(product(range(3), repeat=n))
        inputs = list(product(letters, repeat=n))
        outputs = list(product(range(2), repeat=3))
        counts = [0, 0, 0]
        nonzero = False
        for word in words:
            positions = [[t for t, e in enumerate(word) if i in EDGES[e]] for i in range(3)]
            site = min(range(3), key=lambda i: len(positions[i]))
            counts[site] += copies * 64 ** len(positions[site])

            def local(i, j, x, values):
                seed = 1 + 3 * i + 5 * j + 4 * x + word[0] + 2 * word[1]
                seed += sum((t + 1) * values[t] for t in positions[i])
                return Fraction(seed % 9 - 4, 2)

            for x in outputs:
                direct = 0
                left, right = {}, {}
                for j, values in product(range(copies), inputs):
                    factors = [local(i, j, x[i], values) for i in range(3)]
                    self.assertTrue(all(has_height(a, height) for a in factors))
                    direct += prod(factors)
                    tag = j, tuple(values[t] for t in positions[site])
                    self.assertEqual(left.setdefault(tag, factors[site]), factors[site])
                    right[tag] = right.get(tag, 0) + prod(
                        a for i, a in enumerate(factors) if i != site)
                self.assertTrue(all(has_height(a, height + 8 * n) for a in left.values()))
                self.assertEqual(direct, sum(a * right[tag] for tag, a in left.items()))
                nonzero |= direct != 0
        self.assertTrue(nonzero)
        self.assertTrue(all(counts))
        self.assertEqual(sum(counts), copies * (3 + 6 * 64))
        self.assertLessEqual(sum(counts), copies * 48 ** n)

    def test_copy_and_height_growth(self):
        # Raising the bound to power 15 absorbs both the polynomial
        # and the allowed copies with j^3 <= 2^n.
        self.assertLess(2 ** 6 * 48 ** 15, 64 ** 15)
        n = 600
        copies = 2 ** (n // 3)
        self.assertEqual(copies ** 3, 2 ** n)
        for k in (0, 1, 17, 100):
            penalty = 2 * (k * n + 8 * n) + 6 * n + 1
            self.assertLessEqual(penalty ** 15, 2 ** n)
            self.assertLess(penalty * copies * 48 ** n, 64 ** n)
