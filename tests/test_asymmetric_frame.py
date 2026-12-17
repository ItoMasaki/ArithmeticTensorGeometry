"""Cross-check the triangular search coordinates against Gram reconstruction."""

import unittest
from fractions import Fraction
from itertools import combinations
from random import Random

from arithmetic_tensor_geometry import four_site_gram_exact
from arithmetic_tensor_geometry._asymmetric_frame import frame_bounds


class FrameTests(unittest.TestCase):
    def check_frame(self, frame, bits=48):
        a, b, c, d, e, f = map(Fraction, frame)
        points = ((0, 0, 0), (a, 0, 0), (b, c, 0), (d, e, f))
        expected = tuple(sum((u-v)**2 for u, v in zip(p, q))
                         for p, q in combinations(points, 2))
        profile = four_site_gram_exact(expected, squared=True)
        squares, lo, hi = frame_bounds((a, b, c, d, e, f), bits)
        self.assertEqual(squares, expected)
        self.assertTrue(all(isinstance(v, Fraction) for v in (*squares, lo, hi)))
        self.assertEqual((lo, hi), tuple(map(Fraction, profile.gaussian_width_bounds(bits))))
        self.assertLessEqual(lo, hi)
        self.assertLessEqual(hi - lo, Fraction(1, 1 << bits))

    def test_flat_and_repeated(self):
        for frame in (
            (0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 2, 3),
            (0, 2, 3, 4, 5, 6), (1, -2, 0, 1, 2, 3),
            (-2, 3, 0, 4, 0, 0), (1, 1, 1, 0, 1, 0),
            (4, 0, 4, 1, 1, 0), (4, 0, 4, 4, 0, 0),
        ):
            with self.subTest(frame=frame):
                self.check_frame(frame)

    def test_rational_frames(self):
        rng = Random(810)
        for _ in range(18):
            frame = tuple(Fraction(rng.randint(-5, 5), rng.randint(1, 7)) for _ in range(6))
            with self.subTest(frame=frame):
                self.check_frame(frame)

    def test_rank_boundary(self):
        for f in (0, Fraction(1, 10**80), Fraction(-1, 10**80)):
            self.check_frame((1, 1, 1, 0, 1, f), 90)
