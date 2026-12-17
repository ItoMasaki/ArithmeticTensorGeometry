"""Exact witnesses and budget breakpoints for arbitrary finite supply families."""

import unittest
from fractions import Fraction
from itertools import product

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry import (
    SupplyBudget,
    budget_capacities,
    minimal_excess_demands,
    normalize_supply,
)


class SupplyBudgetTests(unittest.TestCase):
    def test_peak_and_breakpoints(self):
        w = (2, 3, 5)
        result = normalize_supply(iter(w), iter((1, 4, 0)))
        self.assertIsInstance(result, SupplyBudget)
        self.assertEqual(result.peak, 12)
        self.assertEqual(result.capacities, (6, 4, 2))
        self.assertEqual(result.witness, 1)
        self.assertEqual(result.zero_cap, 0)
        self.assertEqual(result.next_peak, 14)
        self.assertEqual(budget_capacities(w, Fraction(139, 10)), result.capacities)
        self.assertEqual(budget_capacities(w, 14), (7, 4, 2))
        self.assertEqual(normalize_supply(w, result.capacities).witness, 0)

    def test_dominance_and_idempotence(self):
        for n in range(1, 4):
            for w in product((0, 1, Fraction(3, 2)), repeat=n):
                for x in product(range(4), repeat=n):
                    r = normalize_supply(w, x)
                    expected = max(v*c for v, c in zip(w, x))
                    self.assertEqual(r.peak, expected)
                    self.assertEqual(w[r.witness]*x[r.witness], expected)
                    self.assertTrue(all(c <= b for c, b in zip(x, r.capacities)))
                    self.assertEqual(budget_capacities(w, expected, zero_cap=r.zero_cap),
                                     r.capacities)
                    again = normalize_supply(w, r.capacities)
                    self.assertEqual((again.peak, again.capacities, again.zero_cap),
                                     (r.peak, r.capacities, r.zero_cap))
                    for v, c in zip(w, r.capacities):
                        self.assertLessEqual(v*c, r.peak)
                        if v:
                            self.assertGreater(v*(c+1), r.peak)
                    if r.next_peak is not None:
                        self.assertGreater(r.next_peak, r.peak)
                        self.assertNotEqual(budget_capacities(w, r.next_peak, zero_cap=r.zero_cap),
                                            r.capacities)

    def test_zero_widths(self):
        mixed = normalize_supply((0, 1, 0, 2), (7, 19, 9, 2))
        self.assertEqual((mixed.zero_cap, mixed.capacities), (9, (9, 19, 9, 9)))
        collapsed = normalize_supply((0, 0), (1, 7))
        self.assertEqual((collapsed.peak, collapsed.capacities), (0, (7, 7)))
        self.assertIsNone(collapsed.next_peak)
        self.assertEqual(budget_capacities((1, 0), 0, zero_cap=4), (0, 4))

    def test_scaling_and_large_inputs(self):
        size = 1 << 2000
        w = (Fraction(1, size), sp.Rational(7, 11), np.int64(2))
        x = (0, 3, np.int64(1 << 62))
        r = normalize_supply(w, x)
        self.assertIsInstance(r.peak, Fraction)
        self.assertTrue(all(isinstance(v, Fraction) for v in r.widths))
        self.assertTrue(all(type(c) is int for c in r.capacities))
        self.assertEqual(r.peak, 1 << 63)
        self.assertEqual(r.capacities[0], size << 63)
        self.assertEqual(r.next_peak, r.peak + Fraction(1, size))
        scale = Fraction(11, 17)
        scaled = normalize_supply((v*scale for v in r.widths), x)
        self.assertEqual(scaled.capacities, r.capacities)
        self.assertEqual(scaled.peak, scale*r.peak)
        self.assertEqual(scaled.next_peak, scale*r.next_peak)

    def test_peak_preservation_can_raise_log_sum(self):
        # At full width one these masses are 5 and 8, with peak 2 in both cases.
        r = normalize_supply((1, 1), (2, 0))
        self.assertEqual(r.peak, 2)
        self.assertGreater(sum(2**c for c in r.capacities), 2**2 + 2**0)

    def test_minimal_excess_matches_exhaustive_search(self):
        for n in range(1, 4):
            for w in product((1, Fraction(3, 2), 3), repeat=n):
                for q in (0, Fraction(1, 2), 2, Fraction(9, 4), 5):
                    expected = set()
                    for t in product(*(range(q // v + 2) for v in w)):
                        total = sum(v*c for v, c in zip(w, t))
                        if total > q and all(c == 0 or total-v <= q for v, c in zip(w, t)):
                            expected.add(t)
                    self.assertCountEqual(minimal_excess_demands(iter(w), q), expected)

    def test_minimal_excess_is_lazy_and_iterative(self):
        large = 1 << 2000
        demands = minimal_excess_demands((2, 1), large)
        self.assertEqual(next(demands), (large//2 + 1, 0))
        self.assertEqual(next(demands), (large//2, 1))
        self.assertEqual(sum(1 for _ in minimal_excess_demands([1]*1100, 0)), 1100)
        for w, q in (((), 1), ((1, 0), 2), ((1,), 1.0), ((2,), -1)):
            with self.assertRaises(ValueError):
                minimal_excess_demands(w, q)

    def test_validation(self):
        for bad in (True, 1.0, -1, "1", None, np.timedelta64(1, "D"), sp.sqrt(2)):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    normalize_supply([bad], [1])
                with self.assertRaises(ValueError):
                    budget_capacities([1], bad)
                with self.assertRaises(ValueError):
                    normalize_supply([1], [bad])
                with self.assertRaises(ValueError):
                    budget_capacities([0], 1, zero_cap=bad)
        for w, x in (([], []), ([1], []), ([1], [0, 1]), (1, [0]), ([2], 1),
                     ([1], [Fraction(1, 2)]), ([Fraction(-1, 4)], [1])):
            with self.assertRaises(ValueError):
                normalize_supply(w, x)
        with self.assertRaises(ValueError):
            budget_capacities([], 1)
