"""Pointwise prices from the six squared Euclidean distances."""

import unittest
from dataclasses import replace
from fractions import Fraction

import sympy as sp

from arithmetic_tensor_geometry import (
    GramTargetResult,
    four_cut_gram_exact,
    four_site_gram_exact,
    gram_target_test,
)


FULL = range(4)
UNIT = four_site_gram_exact((1,) * 6)


class GramTargetTests(unittest.TestCase):
    def check_result(self, result, status, precision=64):
        self.assertIsInstance(result, GramTargetResult)
        self.assertEqual(result.status, status)
        lo, hi = result.margin_lower, result.margin_upper
        self.assertIsInstance(lo, Fraction)
        self.assertIsInstance(hi, Fraction)
        self.assertLessEqual(lo, hi)
        self.assertLessEqual(hi - lo, Fraction(1, 1 << precision))
        if status == "certified":
            self.assertGreaterEqual(lo, 0)
        elif status == "violated":
            self.assertLess(hi, 0)
        else:
            self.assertLess(lo, 0)
            self.assertGreaterEqual(hi, 0)

    def test_regular_tetrahedron_reconstructs_geometric_width(self):
        # The 3/2 cut profile would pass 9 >= 5W. The geometric width
        # gives a negative price. This tests no modular comparison.
        d, s = [(FULL, 5)], [((0, 1), 9)]
        result = gram_target_test(UNIT, d, s, precision=87)
        self.check_result(result, "violated", 87)
        target = 3 * sp.pi / sp.acos(-sp.Rational(1, 3)) - 5
        self.assertTrue((target - result.margin_lower).evalf(80) > 0)
        self.assertTrue((target - result.margin_upper).evalf(80) < 0)
        for w in (sp.Rational(3, 2), 2):
            profile = four_cut_gram_exact(UNIT.cut_masses(w))
            self.assertFalse(profile.matches_gaussian_width)
            self.assertEqual(gram_target_test(profile, d, s, precision=87), result)

    def test_unequal_edges_and_mixed_supports(self):
        profile = four_site_gram_exact((1, 4, 9, 5, 10, 13), squared=True)
        d = [((0, 1, 2), 3), ((0, 1), 1)]
        s = [((0, 3), 4), ((0, 2, 3), 2), ((3,), 8), (FULL, 2)]
        r = gram_target_test(profile, iter(d), iter(s), 1, precision=96)
        self.check_result(r, "certified", 96)
        width = profile.gaussian_width.evalf(100)
        demand = 3 * (3 + sp.sqrt(5)) / 2 + 1
        mass = 2**(12 / width) + 2**((5 + sp.sqrt(13)) / width) + 1 + 4
        target = 1 + sp.log(mass, 2) - demand / width
        self.assertTrue((target - r.margin_lower).evalf(60) > 0)
        self.assertTrue((target - r.margin_upper).evalf(60) < 0)

    def test_common_scores_and_exact_carries(self):
        large = 1 << 2048
        for support in ((), (3,), (0, 1), (0, 2, 3), FULL):
            d = [(support, large), (FULL, 3)]
            s = [(support, large)] * 4
            r = gram_target_test(UNIT, d, s, 1)
            self.check_result(r, "certified")
            self.assertEqual((r.margin_lower, r.margin_upper), (0, 0))
        r = gram_target_test(UNIT, [(FULL, large + 1)], [(FULL, large), ((), 0)])
        self.check_result(r, "violated")
        self.assertEqual(r.margin_lower, -1)
        self.assertGreater(r.margin_upper, -1)

    def test_diameter_normalization_and_large_pair_price(self):
        d, s = [((0, 1), 1 << 320)], [((1, 2, 3), 9)]
        r = gram_target_test(UNIT, d, s)
        self.check_result(r, "violated")
        for factor in (sp.Integer(2)**4096, sp.Rational(1, 3**1800), sp.Rational(2, 7)):
            scaled = four_site_gram_exact((factor,) * 6, squared=True)
            self.assertEqual(gram_target_test(scaled, d, s), r)

    def test_degenerate_placements(self):
        point = four_site_gram_exact([0] * 6)
        r = gram_target_test(point, [(FULL, 99)], [((), 0)] * 3, 12)
        self.check_result(r, "certified")
        self.assertEqual((r.margin_lower, r.margin_upper), (0, 0))
        line = four_site_gram_exact((1, 2, 3, 1, 2, 1))
        r = gram_target_test(line, [((0, 1, 2), 1)], [((1, 2), 1)])
        self.check_result(r, "violated")
        self.assertEqual((r.margin_lower, r.margin_upper), (Fraction(-1, 3),) * 2)
        # Labels 0 and 1 coincide, so the remaining triangle fills the hull.
        triangle = four_site_gram_exact((0, 1, 1, 1, 1, 2), squared=True)
        r = gram_target_test(triangle, [(FULL, 11), ((0, 1), 99)], [((1, 2, 3), 11)])
        self.check_result(r, "certified")
        self.assertEqual((r.margin_lower, r.margin_upper), (0, 0))

    def test_planar_rank_boundary(self):
        # Lift vertex 3 of the unit square by a tiny perpendicular height.
        eps = sp.Rational(1, 10**80)
        for h2, rank in ((eps, 3), (0, 2), (-eps, None)):
            profile = four_site_gram_exact((1, 2, 1+h2, 1, 2+h2, 1+h2), squared=True)
            self.assertEqual(profile.dimension, rank)
            if rank is None:
                with self.assertRaises(ValueError):
                    gram_target_test(profile, [], [((0, 1), 1)])
            else:
                r = gram_target_test(profile, [], [((0, 1), 1)])
                self.check_result(r, "certified")
                self.assertLessEqual(r.margin_lower, Fraction(1, 2))
                self.assertGreater(r.margin_lower, Fraction(1, 2) - Fraction(1, 1 << 60))

    def test_precision_resolves_a_tiny_deficit(self):
        eps = sp.Rational(1, 1 << 90)
        squares = (1, 2, (1+eps)**2, 1, 1+(1+eps)**2, 1+eps**2)
        profile = four_site_gram_exact(squares, squared=True)
        d, s = [((1, 3), 1)], [((0, 2), 1)]
        self.check_result(gram_target_test(profile, d, s), "undecided")
        self.check_result(gram_target_test(profile, d, s, precision=128), "violated", 128)

    def test_invalid_inputs(self):
        irrational = four_site_gram_exact((sp.sqrt(2),) * 6, squared=True)
        impossible = four_cut_gram_exact((1, 1, 1, 0, 0, 0, 0))
        # A forged unit-diameter certificate must still fail the Gram test.
        forged = replace(UNIT, squared_distances=impossible.squared_distances / 4)
        for profile in (irrational, impossible, forged, None):
            with self.assertRaises(ValueError):
                gram_target_test(profile, [], [((), 0)])
        with self.assertRaises(ValueError):
            gram_target_test(four_site_gram_exact([0] * 6), [], [])
        for entry in (((0, 0), 1), ((4,), 1), ((True,), 2), ((2,), -1), ((), 0.5)):
            with self.assertRaises(ValueError):
                gram_target_test(UNIT, [entry], [((), 0)])
            with self.assertRaises(ValueError):
                gram_target_test(UNIT, [], [entry])
        for name in ("selector_bits", "precision"):
            for value in (True, -1, 0.25):
                with self.assertRaises(ValueError):
                    gram_target_test(UNIT, [], [((), 0)], **{name: value})
