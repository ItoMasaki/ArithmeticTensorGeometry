import unittest

import numpy as np

from arithmetic_tensor_geometry.linear import exact_rank, flatten, restrict


class LinearTests(unittest.TestCase):
    def test_flatten_orders_axes_and_complement(self):
        tensor = np.arange(120).reshape(2, 3, 4, 5)
        matrix = flatten(tensor, [2, 0])
        self.assertEqual(matrix.shape, (8, 15))
        self.assertEqual(matrix[6, 8], tensor[1, 1, 2, 3])
        np.testing.assert_array_equal(matrix.T, flatten(tensor, {3, 1}))

    def test_invalid_cut(self):
        for left in ([], [0, 1, 2], [1, 1], [-1], [3], [True], [0.0]):
            with self.subTest(left=left), self.assertRaises(ValueError):
                flatten(np.ones((2, 2, 2)), left)

    def test_local_maps(self):
        tensor = np.arange(24).reshape(2, 3, 4)
        a = np.array([[1, 2], [3, 4], [5, 6]])
        b = np.array([[1j, 1, 0]])
        c = np.eye(4)[:2]
        expected = np.einsum("ijk,ai,bj,ck->abc", tensor, a, b, c)
        np.testing.assert_array_equal(restrict(tensor, (a, b, c)), expected)

    def test_invalid_maps(self):
        for maps in ([np.eye(2)], [np.eye(2), np.eye(2)], [np.ones(2), np.eye(3)]):
            with self.subTest(maps=maps), self.assertRaises(ValueError):
                restrict(np.ones((2, 3)), maps)

    def test_exact_rank(self):
        n = 2**120
        self.assertEqual(exact_rank([[n, n - 1], [n + 1, n]]), 2)
        self.assertEqual(exact_rank([[n, 2 * n], [1, 2]]), 1)
        self.assertEqual(exact_rank(np.zeros((2, 4), dtype=int)), 0)
        a = np.array([
            [0, 0, 0, 2, 3], [0, -3, -6, 4, 1],
            [0, 0, 0, 2, 3], [0, 2, 4, 0, 1],
        ])
        self.assertEqual(exact_rank(a), 3)
        self.assertEqual(exact_rank(a.T), 3)

    def test_reject_nonintegral_input(self):
        for bad in (True, np.bool_(False), 1.0, 2.3, 1j, "3"):
            with self.subTest(bad=bad), self.assertRaises(TypeError):
                exact_rank([[0, bad]])
        with self.assertRaises(ValueError):
            exact_rank([1, 2])


if __name__ == "__main__":
    unittest.main()
