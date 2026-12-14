"""Independent oracles for bounds on small, unstructured input arrays."""

import itertools
import math
import random
import unittest

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry import AbelianCode, search_bounds


class SearchPropertyTests(unittest.TestCase):
    def test_all_nonzero_two_by_two_ternary_matrices(self):
        points = [(0, 0), (3, 4)]
        for a, b, c, d in itertools.product((-1, 0, 1), repeat=4):
            if not any((a, b, c, d)):
                continue
            with self.subTest(entries=(a, b, c, d)):
                tensor = np.array([[a, b], [c, d]])
                # The determinant decides whether the rank is two or one.
                expected = 5 if a * d != b * c else 0
                result = search_bounds(tensor, points, budget=8)
                self.assertTrue(result.verify(tensor, points))
                self.assertTrue(result.is_exact)
                self.assertEqual((result.lower, result.upper), (expected, expected))

    def test_affine_code_values_are_enclosed(self):
        square = [(0, 0), (1, 0), (1, 1), (0, 1)]
        cases = [
            ([2] * 3, [(1, 1, 1)], [0, 1, 0]),
            ([2] * 3, [(1, 0, 1), (0, 1, 1)], [1, 0, 0]),
            ([2] * 4, [(1, 0, 1, 1), (0, 1, 0, 1)], [0, 0, 1, 0]),
            ([3] * 4, [(1, 0, 1, 1), (0, 1, 1, -1)], [0, 1, 0, 0]),
        ]
        for orders, rows, shift in cases:
            points = square[:len(orders)]
            code = AbelianCode(points, orders, rows, offset=shift)
            # The search sees only the dense array. The independent exact
            # value uses the subgroup's projection sizes and Gaussian cuts.
            tensor = code.dense()
            expected = code.cost_exact()
            for budget in (0, 32):
                with self.subTest(rows=rows, budget=budget):
                    result = search_bounds(tensor, points, budget=budget)
                    self.assertTrue(result.verify(tensor, points))
                    self.assertGreaterEqual(float(expected - result.lower), -1e-10)
                    self.assertGreaterEqual(float(result.upper - expected), -1e-10)
                    if result.is_exact:
                        self.assertEqual(sp.simplify(result.lower - expected), 0)

    def test_scaled_permuted_diagonals(self):
        rng = random.Random(5643)
        points = [(0, 0), (3, 0), (0, 4)]  # Half-perimeter 6.
        for q in (2, 3, 4):
            tensor = np.zeros((q,) * 3, dtype=int)
            permutations = [rng.sample(range(q), q) for _ in points]
            for entry in zip(*permutations):
                tensor[entry] = rng.choice((-5, -2, 3, 7))
            with self.subTest(q=q):
                result = search_bounds(tensor, points, budget=256)
                self.assertTrue(result.verify(tensor, points))
                self.assertTrue(result.is_exact)
                self.assertEqual(sp.simplify(result.lower - 6 * sp.log(q, 2)), 0)

    def test_larger_search_budgets_preserve_previous_bounds(self):
        rng = random.Random(511)
        sites = [(0, 0), (2, 0), (0, 3), (2, 1)]
        for shape in ((2, 2, 2), (3, 2, 2), (2, 3, 2, 2)):
            points = sites[:len(shape)]
            values = [rng.choice((-1, 0, 0, 1, 2)) for _ in range(math.prod(shape))]
            tensor = np.array(values).reshape(shape)
            previous = (0, math.inf)
            for budget in (0, 1, 8, 32):
                with self.subTest(shape=shape, budget=budget):
                    result = search_bounds(tensor, points, budget=budget)
                    self.assertTrue(result.verify(tensor, points))
                    lower, upper = float(result.lower), float(result.upper)
                    self.assertLessEqual(lower, upper + 1e-10)
                    self.assertGreaterEqual(lower, previous[0] - 1e-10)
                    self.assertLessEqual(upper, previous[1] + 1e-10)
                    previous = (lower, upper)
