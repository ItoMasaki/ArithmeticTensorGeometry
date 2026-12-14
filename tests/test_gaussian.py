"""Check the Gaussian cut formula independently of the symbolic angle sweep."""

import math
import unittest
from itertools import product

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry import AbelianCode


def midpoint_cost(points, tensor, steps=32768):
    """Integrate log ranks from dense SVDs on a uniform half-circle."""
    n = tensor.ndim
    weights = np.zeros(1 << n)
    for mask in range(1, (1 << n) - 1):
        rows = [i for i in range(n) if mask & (1 << i)]
        cols = [i for i in range(n) if i not in rows]
        m = math.prod(tensor.shape[i] for i in rows)
        matrix = tensor.transpose(rows + cols).reshape(m, -1)
        weights[mask] = np.log2(np.linalg.matrix_rank(matrix))

    angle = (np.arange(steps) + 0.5) * np.pi / steps
    projections = np.column_stack((np.cos(angle), np.sin(angle))) @ np.array(points).T
    order = projections.argsort(axis=1)
    gaps = np.diff(np.take_along_axis(projections, order, axis=1), axis=1)
    cuts = np.bitwise_or.accumulate(1 << order[:, :-1], axis=1)
    return np.pi / 2 * np.sum(gaps * weights[cuts], axis=1).mean()


class GaussianCutTests(unittest.TestCase):
    def test_ternary_code_and_simultaneous_projection_ties(self):
        # Any two of (x, y, x+y, x-y) determine the whole word mod 3.
        # The ordered gaps therefore have weights (1, 2, 1) * log2(3).
        tensor = np.zeros((3,) * 4)
        for x, y in product(range(3), repeat=2):
            tensor[x, y, (x + y) % 3, (x - y) % 3] = 1
        for points, factor in (
            ([(0, 0), (1, 0), (1, 1), (0, 1)], 2 * sp.sqrt(2)),
            ([(5, 0), (0, 0), (3, 0), (1, 0)], 7),
        ):
            with self.subTest(points=points):
                model = AbelianCode(points, [3] * 4, [(1, 0, 1, 1), (0, 1, 1, -1)])
                expected = factor * sp.log(3) / sp.log(2)
                self.assertEqual(sp.simplify(model.cost_exact() - expected), 0)
                self.assertAlmostEqual(
                    float(expected), midpoint_cost(points, tensor), delta=1e-7
                )

    def test_mixed_moduli_and_interior_point(self):
        points = [(-2, 1), (0, 4), (3, 2), (2, -3), (0, 1)]
        moduli = [2, 3, 6, 6, 2]
        generators = [(1, 0, 3, 0, 1), (0, 1, 2, 2, 0), (0, 0, 0, 3, 1)]
        model = AbelianCode(points, moduli, generators, offset=(0, 0, 1, 0, 0))
        tensor = np.zeros(moduli)
        for x, y, z in product(range(2), range(3), range(2)):
            a = (3 * x + 2 * y + 1) % 6
            b = (2 * y + 3 * z) % 6
            tensor[x, y, a, b, (x + z) % 2] = 1
        self.assertAlmostEqual(
            float(model.cost(digits=60)), midpoint_cost(points, tensor), delta=1e-7
        )
