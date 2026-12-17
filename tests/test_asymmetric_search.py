"""Replay the numerical proposals using only exact squared distances."""

import unittest
from fractions import Fraction

from arithmetic_tensor_geometry import four_site_gram_exact, gram_target_test
from arithmetic_tensor_geometry._asymmetric_search import planar_candidate


class PlanarCandidateTests(unittest.TestCase):
    def test_asymmetric_violation(self):
        d = (12, 18, 15, 19)
        squares = planar_candidate(d, 9, 5)
        self.assertEqual(squares, planar_candidate(d, 9, 5))
        self.assertTrue(all(isinstance(q, Fraction) for q in squares))
        profile = four_site_gram_exact(squares, squared=True)
        self.assertTrue(profile.realizable)
        self.assertEqual(profile.dimension, 2)
        supports = ((0, 1), (0, 3), (1, 2), (2, 3), (0, 2), (1, 3))
        demands = [((0, 2), 9), ((1, 3), 5)]
        supplies = tuple(zip(supports, (*d, 0, 0)))
        # The rhombus aligned with the demands misses the violation.
        rhombus = four_site_gram_exact((106, 324, 106, 106, 100, 106), squared=True)
        self.assertGreater(gram_target_test(rhombus, demands, supplies).margin_lower, 0)
        self.assertLess(gram_target_test(profile, demands, supplies).margin_upper,
                        Fraction(-1, 4))

    def test_flat_and_skipped(self):
        squares = planar_candidate((5, 0, 0, 6), 1, 2)
        self.assertEqual(squares, (0, Fraction(1, 4), Fraction(1, 4),
                                   Fraction(1, 4), Fraction(1, 4), 0))
        self.assertIsNone(planar_candidate((1, 1, 1, 1), 1 << 1200, 1))
        self.assertIsNone(planar_candidate((1, 1, 1 << 1200, 1), 1, 1))
