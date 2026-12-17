"""Uniform bounds, attaining configurations and independent pointwise replay."""

import unittest
from fractions import Fraction

import sympy as sp

from arithmetic_tensor_geometry import (
    DiagonalTargetResult,
    diagonal_target_test,
    four_site_gram_exact,
    gram_target_test,
)
from arithmetic_tensor_geometry.diagonal_target import _slope_ok


SIDES = [(0, 1), (0, 3), (1, 2), (2, 3)]
DIAGONALS = [(0, 2), (1, 3)]


def replay(profile, a, b, d, k, precision):
    demands = list(zip(DIAGONALS, (a, b)))
    supplies = [(edge, d) for edge in SIDES] + [(edge, 0) for edge in DIAGONALS]
    return gram_target_test(profile, demands, supplies, k, precision=precision)


class DiagonalTargetTests(unittest.TestCase):
    def check_witness(self, a, b, d, k, bits=80):
        result = diagonal_target_test(a, b, d, k, precision=bits)
        self.assertIsInstance(result, DiagonalTargetResult)
        self.assertIsInstance(result.margin_lower, Fraction)
        self.assertIsInstance(result.margin_upper, Fraction)
        self.assertTrue(result.witness.planar)
        self.assertGreater(result.witness.gaussian_width, 0)
        point = replay(result.witness, a, b, d, k, bits + 12)
        self.assertLessEqual(result.margin_lower, point.margin_upper)
        self.assertGreaterEqual(result.margin_upper, point.margin_lower)
        if result.sharp:
            self.assertLessEqual(result.margin_upper - result.margin_lower, Fraction(1, 1 << bits))
        return result

    def test_clifford_optimal_margin(self):
        result = self.check_witness(9, 512, 1034, 1, 192)
        self.assertTrue(result.sharp)
        self.assertEqual(result.status, "certified")
        self.assertGreater(result.margin_lower, Fraction(79209045469635654, 10**16))
        self.assertLess(result.margin_upper, Fraction(79209045469635655, 10**16))
        n = 9**2 + 512**2
        self.assertEqual(result.witness.gaussian_width, 2*sp.sqrt(n))
        self.assertEqual(result.witness.squared_distances[0, 2], 18**2)
        self.assertEqual(result.witness.squared_distances[1, 3], 1024**2)
        # The two idle branches contribute a positive correction even here.
        precise = self.check_witness(9, 512, 1034, 1, 560)
        self.assertGreater((precise.margin_lower + sp.sqrt(n) - 520).evalf(200), 0)

    def test_slope_boundary_and_odd_capacity(self):
        # At d=10 the slope loses a small positive amount to the idle branches.
        self.assertFalse(self.check_witness(3, 4, 10, 0).sharp)
        r = self.check_witness(3, 4, 11, 0)
        self.assertTrue(r.sharp)
        self.assertEqual(r.status, "certified")
        s = self.check_witness(4, 3, 11, 3)
        self.assertEqual(r.margin_lower + 3, s.margin_lower)
        self.assertEqual(r.margin_upper + 3, s.margin_upper)
        self.assertTrue(self.check_witness(2, 3, 8, 0).sharp)
        self.assertFalse(self.check_witness(2, 3, 7, 0).sharp)

    def test_integer_slope_check(self):
        for d in range(8, 33):
            mass = 4 * sp.Integer(2)**sp.Rational(d, 2)
            cutoff = int(sp.floor((d * mass / (mass + 2))**2 / 4))
            self.assertTrue(_slope_ok(cutoff, d))
            self.assertFalse(_slope_ok(cutoff + 1, d))
        d = 1 << 1024
        self.assertTrue(_slope_ok(d*d//4 - 1, d))
        self.assertFalse(_slope_ok(d*d//4, d))

    def test_zero_demands(self):
        for a, b in ((0, 0), (1, 0), (0, 4)):
            r = self.check_witness(a, b, 1, 0)
            self.assertTrue(r.sharp)
            self.assertEqual(r.witness.dimension, 1 if a+b else 2)
            self.assertEqual(r.status, "violated" if b == 4 else "certified")

    def test_nonsharp_status_and_spatial_checks(self):
        result = self.check_witness(4, 5, 3, 1)
        self.assertFalse(result.sharp)
        self.assertEqual(result.status, "violated")
        self.assertLess(result.margin_upper, 0)
        self.assertEqual(self.check_witness(2, 2, 1, 0).status, "undecided")
        for cap in (7, 19):
            result = self.check_witness(3, 4, cap, 1)
            for squares in ([1]*6, [1, 4, 9, 5, 10, 13], [1, 2, 1, 1, 2, 1]):
                r = four_site_gram_exact(squares, squared=True)
                self.assertLessEqual(result.margin_lower, replay(r, 3, 4, cap, 1, 72).margin_lower)

    def test_invalid_parameters(self):
        for bad in (True, -1, 0.25):
            for key in ("bits_02", "bits_13", "side_bits", "selector_bits", "precision"):
                args = dict(bits_02=3, bits_13=4, side_bits=11, selector_bits=1, precision=8)
                with self.assertRaises(ValueError):
                    diagonal_target_test(**{**args, key: bad})
