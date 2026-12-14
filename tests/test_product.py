import itertools
import math
import unittest

import numpy as np

from arithmetic_tensor_geometry import (
    SharedIndex, SharedProduct, exact_rank, flatten, restrict,
)

TRIANGLE = ((0, 0), (1, 0), (0.5, math.sqrt(3) / 2))


class ProductTests(unittest.TestCase):
    def test_wire_and_diagonal(self):
        wire = SharedProduct(TRIANGLE, [SharedIndex((0, 1), 2)])
        triple = SharedProduct(TRIANGLE, [SharedIndex((0, 1, 2), 2)])
        self.assertEqual(wire.cost(), 1)
        self.assertAlmostEqual(triple.cost(), 1.5)
        self.assertEqual(wire.shape, (2, 2, 1))
        np.testing.assert_array_equal(wire.dense()[:, :, 0], np.eye(2))
        self.assertEqual(wire.cut_rank([2]), 1)
        self.assertEqual(triple.cut_rank([2]), 2)

    def test_grouped_basis_and_local_restriction(self):
        first = SharedProduct(TRIANGLE, [SharedIndex([0, 1], 2)])
        second = SharedProduct(TRIANGLE, [SharedIndex([1, 2], 2)])
        wires = first * second
        np.testing.assert_array_equal(
            wires.dense(), np.kron(first.dense(), second.dense())
        )
        # Keep only equal labels at the middle point: two wires give a diagonal.
        result = restrict(wires.dense(), [np.eye(2), np.eye(4)[[0, 3]], np.eye(2)])
        target = SharedProduct(TRIANGLE, [SharedIndex(range(3), 2)])
        np.testing.assert_array_equal(result, target.dense())
        self.assertLess(target.cost(), wires.cost())

    def test_repeated_supports_and_powers(self):
        y = SharedProduct(TRIANGLE, [SharedIndex([0, 2], 3), SharedIndex([1], 2)])
        self.assertEqual(y.shape, (3, 2, 3))
        self.assertEqual(y.nnz, 6)
        self.assertAlmostEqual(y.cost(), math.log2(3))
        np.testing.assert_array_equal(y.power(2).dense(), np.kron(y.dense(), y.dense()))
        self.assertEqual(y.power(0).dense().item(), 1)
        self.assertEqual(y.power(100).cut_rank({0}), 3**100)
        self.assertAlmostEqual(y.power(100).cost(), 100 * y.cost())
        with self.assertRaises(ValueError):
            y.power(100).dense()

    def test_all_cuts_of_small_products(self):
        sites = [(0, 0), (1, 0), (1, 1), (0, 1)]
        supports = [s for k in range(1, 5) for s in itertools.combinations(range(4), k)]
        for i, a in enumerate(supports):
            b = supports[(i + 6) % len(supports)]
            y = SharedProduct(sites, [SharedIndex(a, 2), SharedIndex(b, 3)])
            dense = y.dense()
            self.assertEqual(dense.sum(), y.nnz)
            for left in supports[:-1]:
                with self.subTest(a=a, b=b, left=left):
                    self.assertEqual(y.cut_rank(left), exact_rank(flatten(dense, left)))

    def test_integrated_cut_ranks(self):
        y = SharedProduct(
            [*TRIANGLE, (0.3, 0.2)],
            [SharedIndex(range(4), 3), SharedIndex([1, 3], 2), SharedIndex([3], 5)],
        )
        self.assertAlmostEqual(y.projected_cost(1024), y.cost(), delta=5e-6)
        self.assertEqual(SharedProduct([(0, 0)], []).projected_cost(), 0)

    def test_invalid_models(self):
        for sites, d in (([0, 0], 2), ([], 3), ([-1], 1), ([0], 0), ([0], True), ([1], 2.5)):
            with self.subTest(sites=sites, d=d), self.assertRaises(ValueError):
                SharedIndex(sites, d)
        with self.assertRaises(ValueError):
            SharedProduct(TRIANGLE, [SharedIndex([3], 2)])
        with self.assertRaises(ValueError):
            SharedProduct([(0, 0), (0, 0)], [])
        y = SharedProduct(TRIANGLE, [])
        for invalid in (0, -1, True, 1.1):
            with self.assertRaises(ValueError):
                y.projected_cost(invalid)
        with self.assertRaises(ValueError):
            y * SharedProduct(TRIANGLE[::-1], [])
        with self.assertRaises(ValueError):
            y.power(-1)
