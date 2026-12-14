import itertools
import math
import unittest

import numpy as np

from arithmetic_tensor_geometry import (
    SharedIndex, SharedProduct, TwoErrorBound, exact_rank, flatten,
)

WIRE = SharedProduct([(0, 0), (1, 0)], [SharedIndex([0, 1], 2)])
TRIPLE = SharedProduct(
    [(0, 0), (1, 0), (0.5, math.sqrt(3) / 2)], [SharedIndex(range(3), 2)]
)


class TwoErrorTests(unittest.TestCase):
    def test_rank_drop_with_both_errors(self):
        # Z = [[1, -2**k], [-2**(-k), 1]] is rank one for every k.
        for k in (1, 4, 32, 100, 600):
            d = 1 << k
            z = [[d, -d * d], [-1, d]]
            g = [[0, d], [0, 0]]
            bound = TwoErrorBound.from_scaled(WIRE, z, g, b=k, q=k)
            self.assertAlmostEqual(bound.epsilon * d, 1 / math.sqrt(2))
            self.assertEqual(exact_rank(z), 1)
            self.assertLessEqual(bound.rank_lower_bound([0]), 1)
            if k == 4:
                self.assertAlmostEqual(bound.rank_lower_bound([0]), 0.9824649356473649)

    def test_two_by_two_error_grid(self):
        # Check the bounds independently using determinants. For a unit wire,
        # the spectral value of a nonzero matrix is log2 of its rank.
        grid = [np.array(v).reshape(2, 2) for v in itertools.product((-1, 0, 1), repeat=4)]
        identity = np.eye(2, dtype=int)
        rank_drops = spectral_checks = 0
        for b, q in ((1, 1), (2, 3), (4, 4)):
            for high, low in itertools.product(grid, repeat=2):
                g = high * (1 << q)
                z = (identity - g) * (1 << b) - low
                bound = TwoErrorBound.from_scaled(WIRE, z, g, b=b, q=q)
                det = int(z[0, 0] * z[1, 1] - z[0, 1] * z[1, 0])
                rank = 2 if det else int(z.any())
                self.assertLessEqual(bound.rank_lower_bound([0]), rank + 1e-12)
                rank_drops += rank < 2
                if bound.alpha + bound.beta < 1:
                    self.assertLessEqual(bound.spectral_lower_bound(), math.log2(rank) + 1e-12)
                    spectral_checks += 1
        self.assertEqual(rank_drops, 134)
        self.assertEqual(spectral_checks, 6723)

    def test_modular_congruence_without_norm_error(self):
        y = TRIPLE.power(2)
        rng = np.random.default_rng(42)
        for _ in range(12):
            g = 2 * rng.integers(-5, 6, size=y.shape)
            z = y.dense() - g
            result = TwoErrorBound.from_scaled(y, z, g, b=0, q=1)
            self.assertEqual(result.epsilon, 0)
            self.assertAlmostEqual(result.spectral_lower_bound(), y.cost())
            self.assertAlmostEqual(result.wire_lower_bound(2), 1.5)
            for site in range(3):
                self.assertEqual(result.rank_lower_bound([site]), 4)
                self.assertGreaterEqual(exact_rank(flatten(z, [site])), 4)

    def test_introductory_and_entropy_bounds(self):
        y = TRIPLE.power(8)
        result = TwoErrorBound(y, b=1, q=9, epsilon=0)
        self.assertEqual(result.beta, 0.1)
        # The target has 2**24 entries, of which only 2**8 are nonzero.
        self.assertAlmostEqual(
            result.spectral_lower_bound(refined=False),
            12 - (0.1 * 24 + 1.5 * math.log2(3)) / 0.9,
        )
        entropy = -0.9 * math.log2(0.9) - 0.1 * math.log2(0.1)
        self.assertAlmostEqual(
            result.spectral_lower_bound(),
            12 - (0.1 * (8 * math.sqrt(3) - 12) + 1.5 * entropy) / 0.9,
        )

    def test_distinct_domains(self):
        for eps in (1 / 3, 0.9):
            result = TwoErrorBound(WIRE, 0, 1, eps)
            self.assertGreaterEqual(result.rank_lower_bound([0]), 0)
            with self.assertRaises(ValueError):
                result.spectral_lower_bound()
        with self.assertRaises(ValueError):
            TwoErrorBound(WIRE, 1, 1, 0.2).wire_lower_bound()

    def test_bad_parameters(self):
        for params in ((0, 0, 0), (-1, 4, 0), (1.2, 3, 0), (1, 2, -0.1),
                       (0, 1, 1), (0, 1, math.nan), (0, 1, math.inf)):
            with self.subTest(params=params), self.assertRaises(ValueError):
                TwoErrorBound(WIRE, *params)
        with self.assertRaises(ValueError):
            TwoErrorBound(WIRE, 0, 2, 0).wire_lower_bound(0)

    def test_bad_input_data(self):
        y = WIRE.dense()
        zeros = y * 0
        for z, g in ((y, y), (y, [0, 0]), (y.T[:1], zeros), (zeros, zeros)):
            with self.assertRaises(ValueError):
                TwoErrorBound.from_scaled(WIRE, z, g, b=0, q=1)
        with self.assertRaises(TypeError):
            TwoErrorBound.from_scaled(WIRE, y.astype(float), zeros, b=0, q=1)
