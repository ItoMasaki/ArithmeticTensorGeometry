"""Uniform asymmetric certificates, independent pointwise replay and budget checks."""

import unittest
from fractions import Fraction
from itertools import combinations

from arithmetic_tensor_geometry import (
    AsymmetricTargetResult,
    asymmetric_target_test,
    diagonal_target_test,
    four_site_gram_exact,
    gram_target_test,
)
from arithmetic_tensor_geometry._asymmetric_boxes import _cell, refine_boxes
from arithmetic_tensor_geometry._asymmetric_frame import frame_bounds

SIDES = ((0, 1), (0, 3), (1, 2), (2, 3))
DIAGONALS = ((0, 2), (1, 3))


def replay(profile, a, b, d, k, bits=100):
    return gram_target_test(profile, zip(DIAGONALS, (a, b)), zip(SIDES+DIAGONALS, (*d, 0, 0)),
                            k, precision=bits)


class AsymmetricTargetTests(unittest.TestCase):
    def check_result(self, a, b, d, k=0, bits=64, budget=0):
        result = asymmetric_target_test(a, b, iter(d), k, precision=bits, max_splits=budget)
        self.assertIsInstance(result, AsymmetricTargetResult)
        self.assertIsInstance(result.margin_lower, Fraction)
        self.assertIsInstance(result.margin_upper, Fraction)
        self.assertTrue(result.witness.realizable)
        self.assertGreater(result.witness.dimension, 0)
        self.assertLessEqual(result.margin_lower, result.margin_upper)
        point = replay(result.witness, a, b, d, k, bits+16)
        self.assertLessEqual(result.margin_lower, point.margin_upper)
        self.assertGreaterEqual(result.margin_upper, point.margin_lower)
        self.assertLessEqual(result.margin_upper-point.margin_upper, Fraction(1, 1 << bits))
        if result.sharp:
            self.assertLessEqual(result.margin_upper-result.margin_lower, Fraction(1, 1 << bits))
        return result

    def test_split_threshold_and_reverse(self):
        for d in ((1, 20, 30, 2), (20, 1, 2, 30), (1, 8, 8, 2)):
            r = self.check_result(1, 3, d, 1, 96, 3)
            self.assertTrue(r.sharp)
            self.assertEqual(r.status, "certified")
            self.assertEqual(r.splits, 0)
            self.assertGreater(r.margin_lower, Fraction(32192809, 10**8))
            self.assertLess(r.margin_upper, Fraction(32192810, 10**8))
            self.assertEqual(r.witness.dimension, 1)
            self.assertEqual(r.witness.squared_distances[0, 2], 1)
            self.assertEqual(r.witness.squared_distances[1, 3], 1)
        self.assertEqual(self.check_result(1, 3, (1, 20, 30, 2)).status, "violated")

    def test_exact_boundary_and_idle_branches(self):
        # Two one-bit sides and four idle branches give total mass eight.
        r = self.check_result(1, 2, (1, 2, 2, 1))
        self.assertTrue(r.sharp)
        self.assertEqual((r.status, r.margin_lower, r.margin_upper), ("certified", 0, 0))
        zero = self.check_result(0, 0, (0, 0, 0, 0))
        self.assertTrue(zero.sharp)
        self.assertGreater(zero.margin_lower, Fraction(25849, 10000))
        self.assertLess(zero.margin_upper, Fraction(25850, 10000))

    def test_one_diagonal_and_relabeling(self):
        d = (2, 4, 4, 8)
        x = self.check_result(2, 0, d)
        y = self.check_result(0, 2, d)
        self.assertTrue(x.sharp and y.sharp)
        self.assertEqual(x.margin_lower, y.margin_lower)
        self.assertEqual(x.witness.squared_distances[0, 1], Fraction(25, 36))
        self.assertEqual(x.witness.squared_distances[0, 3], Fraction(9, 16))
        self.assertEqual(y.witness.squared_distances[1, 2], Fraction(9, 16))
        self.assertTrue(self.check_result(1, 0, (0, 1, 0, 1)).sharp)
        # An irrational optimal split has a rational near-minimizer.
        for a, b, caps in ((30, 0, (2, 3, 7, 11)), (0, 30, (2, 7, 3, 11))):
            r = self.check_result(a, b, caps, 1, 96)
            self.assertFalse(r.sharp)
            self.assertLess(r.margin_upper - r.margin_lower, Fraction(1, 1 << 96))

    def test_clifford_and_four_distinct_capacities(self):
        old = diagonal_target_test(9, 512, 1034, 1)
        uniform = self.check_result(9, 512, (1034,)*4, 1)
        self.assertTrue(uniform.sharp)
        self.assertLessEqual(uniform.margin_lower, old.margin_upper)
        self.assertGreaterEqual(uniform.margin_upper, old.margin_lower)
        d = (1034, 1037, 1036, 1035)
        r = self.check_result(9, 512, d, 1, budget=8)
        self.assertFalse(r.sharp)
        self.assertEqual(r.status, "certified")
        self.assertGreater(r.margin_lower, Fraction(86658, 10000))
        self.assertLess(r.margin_upper, Fraction(86701, 10000))
        # Integer witness in GeoAsymWitness, independent of the optimizer.
        points = ((90000, -4946), (0, 5122473), (-90000, 4946), (0, -5117527))
        squares = tuple((x-u)**2+(y-v)**2 for (x, y), (u, v) in combinations(points, 2))
        p = four_site_gram_exact(squares, squared=True)
        bound = replay(p, 9, 512, d, 1)
        self.assertLess(bound.margin_upper, Fraction(8671, 1000))
        self.assertGreater(bound.margin_lower, r.margin_lower)

    def test_strict_violation_and_unresolved_sign(self):
        d = (12, 18, 15, 19)
        r = self.check_result(9, 5, d, budget=4)
        self.assertEqual(r.status, "violated")
        self.assertLess(r.margin_upper, Fraction(-1, 4))
        self.assertFalse(r.sharp)
        shifted = self.check_result(9, 5, d, 1, budget=4)
        self.assertEqual(shifted.status, "undecided")
        self.assertEqual(shifted.margin_lower, r.margin_lower+1)
        self.assertEqual(shifted.margin_upper, r.margin_upper+1)

    def test_boxes_and_spatial_replay(self):
        d = (8, 9, 10, 11)
        small = self.check_result(9, 3, d, budget=1)
        large = self.check_result(9, 3, d, budget=20)
        self.assertEqual(large.splits, 20)
        self.assertLessEqual(small.margin_lower, large.margin_lower)
        self.assertGreaterEqual(small.margin_upper, large.margin_upper)
        for squares in ((1,)*6, (1, 4, 9, 5, 10, 13), (1, 2, 1, 1, 2, 1)):
            p = four_site_gram_exact(squares, squared=True)
            self.assertLessEqual(large.margin_lower, replay(p, 9, 3, d, 0).margin_lower)

        # A local box in the interior of rank three, with one face fixed.
        x = tuple(map(Fraction, (1, 0, 1, 0, 0, 1)))
        left = tuple(t - (Fraction(1, 512) if i else 0) for i, t in enumerate(x))
        lo, hi, center = _cell(d, 9, 3, left, x, 65)
        for y in (left, x, left[:3]+x[3:]):
            p = four_site_gram_exact(frame_bounds(y, 64)[0], squared=True)
            self.assertLessEqual(lo, replay(p, 9, 3, d, 0).margin_lower)
        p = four_site_gram_exact(center, squared=True)
        self.assertGreaterEqual(hi, replay(p, 9, 3, d, 0).margin_lower)
        self.assertLess(hi-lo, Fraction(1, 4))

    def test_refinement_without_initial_certificates(self):
        # Exercise the adaptive cover independently of the global lower bounds.
        d = (1, 10, 12, 2)
        lower, upper, squares, n = refine_boxes(d, 3, 1, 35, 28, Fraction(-10), Fraction(20))
        exact = self.check_result(3, 1, d)
        self.assertEqual(n, 28)
        self.assertGreater(lower, -10)
        self.assertLessEqual(lower, exact.margin_upper)
        self.assertGreaterEqual(upper, exact.margin_lower)
        self.assertLess(upper, 20)
        p = four_site_gram_exact(squares, squared=True)
        self.assertGreaterEqual(upper, replay(p, 3, 1, d, 0).margin_lower)

    def test_unbounded_integer_scale(self):
        n = 1 << 1100
        r = self.check_result(n, 2, (1, n, n+1, 2), n, 24)
        self.assertTrue(r.sharp)
        self.assertGreater(r.margin_lower, 1)
        u = self.check_result(1, 2, (n, n+1, n+2, n+3), bits=12, budget=1)
        self.assertGreater(u.margin_lower, n//2 - 4)
        # A huge demand would make eager symbolic factorization of the
        # losing rhombus prohibitively expensive.
        huge = asymmetric_target_test((1 << 15000)+1, 1, (10, 50, 20, 80),
                                      precision=4, max_splits=0)
        self.assertEqual(huge.status, "violated")
        self.assertEqual(huge.witness.dimension, 1)

    def test_invalid_arguments(self):
        for invalid in ((), (1, 2), (1,)*5, 3, None, (0, 1, 2, True), (2, -1, 1, 0), "1234"):
            with self.assertRaises(ValueError):
                asymmetric_target_test(1, 2, invalid)
        for invalid in (True, 0.25, -1):
            for key in ("bits_02", "bits_13", "selector_bits", "precision", "max_splits"):
                args = dict(bits_02=1, bits_13=2, selector_bits=0, side_bits=(1, 2, 3, 4))
                with self.assertRaises(ValueError):
                    asymmetric_target_test(**{**args, key: invalid})
