"""Exact finite price witnesses, independent of modular reachability."""

import unittest
from fractions import Fraction
from itertools import product

import numpy as np

from arithmetic_tensor_geometry import RateObstruction, rate_obstruction


class RateObstructionTests(unittest.TestCase):
    def test_hamming_square(self):
        # Clifford.square_comparison supplies the separate relation.
        w = (1, 1, 1, 1, 2, 2)
        x = (1034,) * 4 + (0, 0)
        t = (0, 0, 0, 0, 9, 512)
        r = rate_obstruction(iter(w), iter(x), iter(t), 1, 2)
        self.assertIsInstance(r, RateObstruction)
        self.assertEqual((r.widths, r.capacities, r.demand), (w, x, t))
        self.assertEqual(r.normalized_capacities, (1034,) * 4 + (517, 517))
        self.assertEqual((r.peak, r.demand_cost, r.comparison), (1034, 1042, (3, 6, 1)))
        self.assertEqual(r.minimal_demand, t)
        self.assertIsNone(rate_obstruction(w, x, t, 2, 2))
        self.assertIsNone(rate_obstruction(w, x, (0, 0, 0, 0, 8, 512), 1, 2))

    def test_exact_threshold_and_singleton(self):
        self.assertIsNone(rate_obstruction([1], [3], [5], 2, 1))
        self.assertEqual(rate_obstruction([1], [3], [20], 2, 1).minimal_demand, (6,))
        self.assertIsNone(rate_obstruction([2] * 4, [0] * 4, [1] * 4, 0, 4))
        r = rate_obstruction([2] * 4, [0] * 4, [7] * 4, 0, 4)
        self.assertEqual((r.minimal_demand, r.minimal_comparison), ((0, 0, 0, 5), (5, 4, 2)))

    def test_strict_sign_and_reduced_demand(self):
        w = (Fraction(1, 3), Fraction(5, 4), Fraction(3, 2))
        for x in ((0, 0, 0), (2, 1, 0), (0, 2, 3)):
            peak = max(v * c for v, c in zip(w, x))
            for k, t in product(range(2), product(range(5), repeat=3)):
                def violates(y):
                    gap = (sum(v * b for v, b in zip(w, y)) - peak) / 2 - k
                    return gap > 0 and 2**gap.numerator > 3**gap.denominator

                r = rate_obstruction(w, x, t, k, 2)
                self.assertEqual(r is not None, violates(t))
                if r is None:
                    continue
                u = r.minimal_demand
                self.assertTrue(violates(u))
                self.assertTrue(all(a <= b for a, b in zip(u, t)))
                self.assertEqual(r.minimal_cost, sum(v * a for v, a in zip(w, u)))
                for p, m, q in (r.comparison, r.minimal_comparison):
                    self.assertGreater(2**p, m**q)
                for i, c in enumerate(u):
                    if c:
                        self.assertFalse(violates(u[:i] + (c - 1,) + u[i+1:]))

    def test_large_exponents_and_near_boundary(self):
        # Neighbors on opposite sides of log2(3), both rounded to the same float.
        q = 10**30
        p = 1584962500721156181453738943947
        for n, strict in ((p, False), (p+1, True)):
            r = rate_obstruction([Fraction(n, 2*q), 1, 1], [0]*3, [2, 0, 0], 0, 1)
            self.assertEqual(r is not None, strict)
        huge = 1 << 2000
        r = rate_obstruction([1, 1, 1], [huge, 0, 0], [0, 0, 2*huge], 0, 1)
        self.assertEqual(r.minimal_demand, (0, 0, huge+2))
        tiny = Fraction(1, huge)
        self.assertIsNone(rate_obstruction([1, tiny, 1], [0]*3, [1, 1, 0], 0, 1))
        r = rate_obstruction([1, tiny], [0, 0], [1, 1], 0, 1)
        self.assertEqual(r.minimal_comparison, (huge+1, 2, huge))

    def test_validation_and_integer_conversion(self):
        for w, x, t, k, d in (
            ([], [], [], 0, 1), ([0], [0], [1], 0, 1), ([1], [1], [1], 0, 0),
            ([1], [0], [1], 0, 1.0), ([1], [], [1], 0, 1), ([1], [1], [], 0, 1),
            ([1], [1], [-1], 0, 1), ([1], [0], [1], True, 1), ([1], [1], 2, 0, 1),
            ([1], [1], [1.0], 0, 1), ([1], [True], [1], 0, 1),
        ):
            with self.assertRaises(ValueError):
                rate_obstruction(w, x, t, k, d)
        x = np.int64(1 << 62)
        r = rate_obstruction([np.int64(2)], [x], [x+np.int64(1)], np.int64(0), 2)
        self.assertEqual(r.peak, 1 << 63)
        self.assertIs(type(r.capacities[0]), int)
