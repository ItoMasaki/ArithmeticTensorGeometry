"""Line witnesses and their one-diagonal slope certificates."""

import unittest
from fractions import Fraction

from arithmetic_tensor_geometry._asymmetric_line import line_candidate


class LineCandidateTests(unittest.TestCase):
    def test_interior_and_slope(self):
        d = (2, 4, 4, 8)
        xy = (Fraction(5, 6), Fraction(3, 4))
        self.assertEqual(line_candidate(d, 20, 48), (*xy, True))
        self.assertEqual(line_candidate(d, 1, 48), (*xy, False))
        self.assertEqual(line_candidate(d[::-1], 20, 48),
                         (Fraction(1, 4), Fraction(1, 6), True))

    def test_path_slope_difference(self):
        # Here the normalized slope difference is below 2 but the sum
        # exceeds 2. Both path orders must give the same decision.
        for d in ((2, 4, 4, 8), (4, 2, 8, 4)):
            self.assertTrue(line_candidate(d, 2, 48)[2])
            self.assertFalse(line_candidate(d, 1, 48)[2])
        self.assertEqual(line_candidate((2, 4, 4, 2), 0, 48),
                         (Fraction(5, 6), Fraction(1, 6), True))

    def test_endpoints_and_zero(self):
        for d in ((1, 8, 2, 2), (2, 17, 9, 2), (0, 5, 8, 0)):
            with self.subTest(d=d):
                self.assertEqual(line_candidate(d, 8, 32), (1, 0, True))
        self.assertEqual(line_candidate((0, 5, 8, 0), 0, 32), (1, 0, True))
        self.assertEqual(line_candidate((0, 0, 0, 0), 0, 0),
                         (Fraction(1, 2), Fraction(1, 2), True))

    def test_irrational_and_boundary(self):
        # This endpoint misses the exact derivative threshold by one.
        x, y, exact = line_candidate((8, 2047, 2047, 8), 100, 64)
        self.assertFalse(exact)
        self.assertEqual(x + y, 1)
        self.assertLess(x, 1)
        self.assertGreater(x, Fraction(999, 1000))
        self.assertEqual(line_candidate((8, 2048, 2048, 8), 100, 64), (1, 0, True))

    def test_large_capacities(self):
        n = 10**100
        self.assertEqual(line_candidate((n,)*4, 0, 24),
                         (Fraction(1, 2), Fraction(1, 2), True))
        self.assertTrue(line_candidate((n, 2*n, n, 2*n), n, 24)[2])
        self.assertFalse(line_candidate((n, 2*n, n, 2*n), n - 1, 24)[2])
        self.assertEqual(line_candidate((n, 2*n, 2*n, n), n, 24),
                         (Fraction(2*n + 1, 3*n), Fraction(n - 1, 3*n), True))
