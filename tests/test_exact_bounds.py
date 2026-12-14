import unittest
from decimal import Decimal
from fractions import Fraction

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry.bounds import TwoErrorBound
from arithmetic_tensor_geometry.exact import ExactSharedProduct, evaluate
from arithmetic_tensor_geometry.exact_bounds import ExactTwoErrorBound
from arithmetic_tensor_geometry.product import SharedIndex, SharedProduct


WIRE = ExactSharedProduct([(0, 0), (1, 0)], [SharedIndex((0, 1), 2)])


class ExactBoundTests(unittest.TestCase):
    def test_rank_drop_retains_irrational_norm(self):
        bound = ExactTwoErrorBound.from_scaled(
            WIRE, [[16, -256], [-1, 16]], [[0, 16], [0, 0]], b=4, q=4
        )
        self.assertEqual(bound.epsilon, sp.sqrt(2) / 32)
        self.assertEqual(bound.beta, sp.Rational(1, 2))
        # epsilon**2 = 1/512, so epsilon / sqrt(1 - epsilon**2) = 1/sqrt(511).
        expected = sp.Rational(511, 2048) * (4 - sp.log(1 + 1 / sp.sqrt(511), 2))
        rank = bound.rank_lower_bound([0])
        self.assertEqual(sp.simplify(rank - expected), 0)
        self.assertFalse(rank.has(sp.Float))
        self.assertLess(abs(evaluate(rank, 90) - expected.evalf(100)), sp.Rational(1, 10**88))

    def test_scaled_input_beyond_float_range(self):
        d = 1 << 1200
        bound = ExactTwoErrorBound.from_scaled(
            WIRE, [[d, -d**2], [-1, d]], [[0, d], [0, 0]], b=1200, q=1200
        )
        self.assertEqual(bound.epsilon**2, sp.Rational(1, 2 * d**2))
        self.assertNotEqual(bound.epsilon, 0)
        self.assertGreater(evaluate(bound.alpha, 60), 0)

    def test_exact_modular_bound_and_wire_correction(self):
        y = ExactSharedProduct(
            [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)],
            [SharedIndex(range(3), 8)],
        )
        g = np.full(y.shape, -16, dtype=int)
        bound = ExactTwoErrorBound.from_scaled(y, y.dense() - g, g, b=0, q=4)
        self.assertEqual(bound.epsilon, 0)
        self.assertEqual(bound.spectral_lower_bound(), sp.Rational(9, 2))
        self.assertEqual(bound.wire_lower_bound(2), 3)
        self.assertEqual(bound.wire_lower_bound(16), 0)
        self.assertEqual(bound.rank_lower_bound([0, 2]), 8)
        with self.assertRaises(ValueError):
            bound.wire_lower_bound(0)

    def test_nonzero_entropy_and_introductory_bounds(self):
        # Symmetric triangle: the best of the four trial centers is its centroid.
        triangle = ExactSharedProduct(
            [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)],
            [SharedIndex(range(3), 256)],
        )
        bound = ExactTwoErrorBound(triangle, b=1, q=1, epsilon=0)
        self.assertEqual(sp.simplify(bound.spectral_lower_bound() - (21 - 8 * sp.sqrt(3))), 0)
        intro = -12 - 3 * sp.log(3, 2)
        self.assertEqual(sp.simplify(bound.spectral_lower_bound(refined=False) - intro), 0)

    def test_compare_numeric_backend(self):
        points = [(0, 0), (3, 0), (0, 4)]
        indices = [SharedIndex([0, 1], 3), SharedIndex([0, 2], 4)]
        symbolic = ExactTwoErrorBound(ExactSharedProduct(points, indices), 2, 7, Decimal("0.01"))
        numeric = TwoErrorBound(SharedProduct(points, indices), 2, 7, 0.01)
        self.assertEqual(symbolic.epsilon, sp.Rational(1, 100))
        for refined in (True, False):
            expression = symbolic.spectral_lower_bound(refined=refined)
            self.assertFalse(expression.has(sp.Float))
            self.assertAlmostEqual(
                float(evaluate(expression, 40)), numeric.spectral_lower_bound(refined=refined)
            )

    def test_strict_threshold_with_nearby_rationals(self):
        step = Fraction(1, 10**80)
        below = ExactTwoErrorBound(WIRE, 0, 1, Fraction(1, 3) - step)
        value = below.spectral_lower_bound(refined=False)
        self.assertLess(evaluate(value, 40), -10**78)
        for epsilon in (Fraction(1, 3), Fraction(1, 3) + step):
            with self.assertRaises(ValueError):
                ExactTwoErrorBound(WIRE, 0, 1, epsilon).spectral_lower_bound()
        with self.assertRaises(ValueError):
            ExactTwoErrorBound(WIRE, 1, 1, (sp.sqrt(2) - 1) / 3).spectral_lower_bound()

    def test_wire_clamp_near_threshold(self):
        for k in (25, 100, 400):
            eps = sp.Rational(1, 3) - sp.Rational(1, 10**k)
            bound = ExactTwoErrorBound(WIRE, 0, 1, eps)
            with self.subTest(k=k):
                self.assertLess(evaluate(bound.spectral_lower_bound(), 40), 0)
                self.assertEqual(evaluate(bound.wire_lower_bound(), 40), 0)

    def test_rank_clamp_near_zero(self):
        threshold = 1 / sp.sqrt(2)
        step = sp.Rational(1, 10**400)
        for delta in (-step, 0, step):
            bound = ExactTwoErrorBound(WIRE, 0, 1, threshold + delta)
            value = evaluate(bound.rank_lower_bound([0]), 40)
            if delta < 0:
                self.assertGreater(value, 0)
                self.assertLess(value, 3 * step)
            else:
                self.assertEqual(value, 0)

    def test_invalid_inputs(self):
        for params in ((-1, 1, 0), (1, 0, 0), (0, 1, -1), (0, 1, 1)):
            with self.assertRaises(ValueError):
                ExactTwoErrorBound(WIRE, *params)
        with self.assertRaises(ValueError):
            ExactTwoErrorBound.from_scaled(WIRE, WIRE.dense(), WIRE.dense(), b=0, q=1)
        with self.assertRaises(TypeError):
            ExactTwoErrorBound.from_scaled(WIRE, np.eye(2), np.zeros((2, 2)), b=0, q=1)
