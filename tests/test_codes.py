import itertools
import random
import unittest
from math import lcm

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry.codes import AbelianCode
from arithmetic_tensor_geometry.linear import exact_rank, flatten


SQUARE = ((0, 0), (1, 0), (1, 1), (0, 1))


class AbelianCodeTests(unittest.TestCase):
    def test_square_and_coset(self):
        # (x, y, x, x+y) over F_2. Single-site ranks are 2, adjacent pairs 4.
        # Projected log-rank integral at angle t is 2 max(|cos t|, |sin t|).
        generators = [(1, 0, 1, 1), (0, 1, 0, 1)]
        code = AbelianCode(SQUARE, [2] * 4, generators)
        translated = AbelianCode(SQUARE, [2] * 4, generators, offset=[0, 0, 1, 0])
        self.assertFalse(np.array_equal(code.dense(), translated.dense()))
        for model in (code, translated):
            self.assertEqual(model.nnz, 4)
            self.assertEqual(model.cut_rank([0]), 2)
            self.assertEqual(model.cut_rank([1, 0]), 4)
            self.assertEqual(model.cut_rank([0, 2]), 2)
            self.assertEqual(sp.simplify(model.cost_exact() - 2 * sp.sqrt(2)), 0)
            error = abs(model.cost(80) - sp.N(2 * sp.sqrt(2), 80))
            self.assertLess(error, sp.Rational(1, 10**78))

    def test_mixed_radix_and_dependent_generators(self):
        model = AbelianCode(
            SQUARE[:2], [2, (3, 2)],
            [(1, 1, 1), (2, 2, 2), (-1, -1, -1), (1, 1, 1), (0, 0, 0)],
            offset=[0, -1, 1],
        )
        expected = np.zeros((2, 6), dtype=int)
        for j in range(6):
            expected[j % 2, 2 * ((j - 1) % 3) + (j + 1) % 2] = 1
        np.testing.assert_array_equal(model.dense(), expected)
        self.assertEqual(model.nnz, 6)
        self.assertEqual(model.projection_size([]), 1)
        self.assertEqual(model.projection_size([1]), 6)
        self.assertEqual(model.projection_size([0, 1]), 6)
        self.assertEqual(model.cut_rank([1]), 2)
        self.assertEqual(model.cost_exact(), 1)

    def test_singletons_and_full_space(self):
        code = AbelianCode([(0, 0)], [3], [], offset=[-1])
        np.testing.assert_array_equal(code.dense(), [0, 0, 1])
        self.assertEqual(code.cost_exact(), 0)
        full = AbelianCode(SQUARE[:3], [2, 1, 3], [(1, 0, 1)])
        np.testing.assert_array_equal(full.dense(), np.ones((2, 1, 3)))
        self.assertEqual(full.cut_rank([0]), 1)
        self.assertEqual(full.cost_exact(), 0)

    def test_large_composite_alphabet_without_enumeration(self):
        d = 2**130 * 3**20
        code = AbelianCode(SQUARE[:2], [d, d], [(6, 6), (12, 12)])
        self.assertEqual(code.nnz, d // 6)
        self.assertEqual(code.cut_rank([0]), d // 6)
        with self.assertRaises(ValueError):
            code.dense()

    def test_small_codes_against_independent_enumeration(self):
        rng = random.Random(412)
        for orders in [(2, 4, 3), (4, 6, 2), (2, 3, 2, 2), (3, 3, 3, 3)]:
            n = len(orders)
            for count in range(3):
                rows = [tuple(rng.randrange(m) for m in orders) for _ in range(count)]
                offset = tuple(rng.randrange(m) for m in orders)
                code = AbelianCode(SQUARE[:n], orders, rows, offset=offset)
                array = np.zeros(orders, dtype=int)
                for coeffs in itertools.product(range(lcm(*orders)), repeat=count):
                    word = tuple(
                        (offset[j] + sum(c * r[j] for c, r in zip(coeffs, rows))) % m
                        for j, m in enumerate(orders)
                    )
                    array[word] = 1
                np.testing.assert_array_equal(code.dense(), array)
                self.assertEqual(code.nnz, array.sum())
                for k in range(1, n):
                    for left in itertools.combinations(range(n), k):
                        self.assertEqual(code.cut_rank(left), exact_rank(flatten(array, left)))

    def test_validation(self):
        for orders in ([0, 2], [2, -3], [True, 2], [2, 1.5], [2], [2, ()]):
            with self.subTest(orders=orders), self.assertRaises(ValueError):
                AbelianCode(SQUARE[:2], orders, [])
        for row in ([1], [1, 2, 3], [1, 1.0], [0, True], [0, [2]], [1, np.timedelta64(2)]):
            with self.subTest(row=row), self.assertRaises(ValueError):
                AbelianCode(SQUARE[:2], [2, 3], [row])
            with self.subTest(offset=row), self.assertRaises(ValueError):
                AbelianCode(SQUARE[:2], [2, 3], [], offset=row)
        code = AbelianCode(SQUARE[:2], [2, 4], [(1, 2)])
        for invalid in ([1, 1], [2], [-1], [False]):
            with self.assertRaises(ValueError):
                code.projection_size(invalid)
        with self.assertRaises(ValueError):
            code.cut_rank([])
        with self.assertRaises(ValueError):
            code.dense(max_entries=7)
