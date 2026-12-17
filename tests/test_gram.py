"""Exact realization and separation certificates for four labeled sites."""

import unittest
from fractions import Fraction
from itertools import combinations

import sympy as sp

from arithmetic_tensor_geometry import (
    ExactFourSiteGram,
    four_cut_gram_exact,
    four_site_gram_exact,
)


PAIRS = tuple(combinations(range(4), 2))


class GramTests(unittest.TestCase):
    def check_certificate(self, result, squares, dimension):
        self.assertIsInstance(result, ExactFourSiteGram)
        self.assertIsInstance(result.gram, sp.ImmutableMatrix)
        self.assertEqual(result.gram.shape, (3, 3))
        self.assertIsInstance(result.squared_distances, sp.ImmutableMatrix)
        self.assertEqual([result.squared_distances[i, j] for i, j in PAIRS], list(squares))
        self.assertEqual(result.dimension, dimension)
        self.assertEqual(result.realizable, dimension is not None)
        self.assertEqual(result.planar, dimension is not None and dimension <= 2)
        for n in range(5):
            self.assertEqual(result.fits(n), dimension is not None and dimension <= n)

        # Verify the witnesses directly against the supplied distances.
        if dimension is None:
            self.assertIsNone(result.coordinates)
            w = result.obstruction
            self.assertEqual(len(w), 4)
            self.assertEqual(sp.simplify(sum(w)), 0)
            energy = sum(2 * w[i] * w[j] * d2 for (i, j), d2 in zip(PAIRS, squares))
            self.assertGreater(sp.simplify(energy), 0)
            self.assertEqual(sp.simplify(result.obstruction_energy - energy), 0)
        else:
            self.assertIsNone(result.obstruction)
            self.assertIsNone(result.obstruction_energy)
            points = result.coordinates
            self.assertEqual(points[0], (0,) * dimension)
            self.assertEqual(tuple(map(len, points)), (dimension,) * 4)
            for (i, j), d2 in zip(PAIRS, squares):
                got = sum((x - y)**2 for x, y in zip(points[i], points[j]))
                self.assertEqual(sp.simplify(got - d2), 0)

    def test_unit_square(self):
        diag = sp.sqrt(2)
        r = four_site_gram_exact((1, diag, 1, 1, diag, 1))
        self.check_certificate(r, (1, 2, 1, 1, 2, 1), 2)
        self.assertEqual(four_site_gram_exact(r.squared_distances, squared=True), r)
        self.assertEqual(r.gram, sp.Matrix([[1, 1, 0], [1, 2, 1], [0, 1, 1]]))
        self.assertEqual(r.determinant, 0)

    def test_tetrahedron_and_cut_order(self):
        matrix = [[int(i != j) for j in range(4)] for i in range(4)]
        r = four_site_gram_exact(matrix)
        self.check_certificate(r, (1,) * 6, 3)
        self.assertEqual(r.determinant, sp.Rational(1, 2))
        self.assertEqual(four_cut_gram_exact((0.5,) * 4 + (0,) * 3).gram, r.gram)
        self.assertEqual(four_cut_gram_exact((0,) * 4 + (Fraction(1, 2),) * 3).gram, r.gram)
        asymmetric = four_cut_gram_exact((1, 3, 7, 11, 19, 31, 43))
        self.check_certificate(asymmetric, [d**2 for d in (78, 70, 62, 60, 76, 92)], 3)

    def test_coincident_sites_and_line(self):
        for edges, dim in (((0,) * 6, 0), ((1, 2, 3, 1, 2, 1), 1),
                           ((0, 3, 4, 3, 4, 5), 2)):
            with self.subTest(edges=edges):
                self.check_certificate(four_site_gram_exact(edges), [v**2 for v in edges], dim)

    def test_infeasible_cut_profiles(self):
        # The three-spoke star passes the earlier product inequalities.
        star = four_cut_gram_exact((1, 1, 1, 0, 0, 0, 0))
        self.check_certificate(star, (4, 4, 1, 4, 1, 1), None)
        self.assertEqual(star.determinant, -4)
        hamming = four_cut_gram_exact((0, 0, 0, 0, 1, 0, 1))
        self.check_certificate(hamming, (1, 4, 1, 1, 4, 1), None)
        self.assertEqual(hamming.determinant, -16)

    def test_nonmetric_determinant_traps(self):
        # Positive determinant with two negative eigenvalues, then a
        # singular matrix with zero diagonal and a nonzero off-diagonal.
        for squares, det in (((1, 16, 256, 1, 193, 16), 20480),
                             ((0, 0, 0, 1, 0, 0), 0)):
            with self.subTest(squares=squares):
                r = four_site_gram_exact(squares, squared=True)
                self.assertEqual(r.determinant, det)
                self.check_certificate(r, squares, None)

    def test_opposite_sides_of_planarity(self):
        eps = sp.Rational(1, 10**90)
        for e, dim in ((eps, 3), (0, 2), (-eps, None)):
            squares = (1, 1, 1, 2, sp.Rational(4, 5), sp.Rational(2, 5) + 2 * e)
            r = four_site_gram_exact(squares, squared=True)
            self.assertEqual(r.determinant, e * (sp.Rational(8, 5) - e))
            self.check_certificate(r, squares, dim)

    def test_bad_data(self):
        matrix = [[int(i != j) for j in range(4)] for i in range(4)]
        for bad in ((1,) * 5, (1,) * 7, matrix[:-1], [[1, 1, 1, 1]] + matrix[1:],
                    [[0, 2, 1, 1]] + matrix[1:], [[0, 1]] + matrix[1:]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                four_site_gram_exact(bad)
        for x in (-1, float("nan"), float("inf"), "1", sp.Symbol("x", real=True)):
            with self.subTest(x=x):
                with self.assertRaises(ValueError):
                    four_site_gram_exact((x,) + (1,) * 5)
                with self.assertRaises(ValueError):
                    four_cut_gram_exact((x,) + (1,) * 6)
        with self.assertRaises(ValueError):
            four_cut_gram_exact((1,) * 6)
        with self.assertRaises(ValueError):
            four_site_gram_exact((1,) * 6, squared="False")
        r = four_site_gram_exact((1,) * 6)
        for n in (-1, 1.5, True):
            with self.assertRaises(ValueError):
                r.fits(n)

    def test_cut_profiles_with_fixed_pair_distances(self):
        base = four_site_gram_exact((1,) * 6)
        self.assertIsNone(base.supplied_width)
        self.assertIsNone(base.planar_width)
        self.assertEqual(base.cut_width_interval, (sp.Rational(3, 2), 2))
        for t in (sp.S.Zero, sp.Rational(1, 7), sp.S.Half):
            width = sp.Rational(3, 2) + t
            weights = base.cut_masses(width)
            self.assertEqual(weights, (t,) * 4 + (sp.S.Half - t,) * 3)
            profile = four_cut_gram_exact(weights)
            self.assertEqual(profile.gram, base.gram)
            self.assertEqual(profile.supplied_width, width)
        for invalid in (1, sp.Rational(20001, 10000)):
            with self.assertRaises(ValueError):
                base.cut_masses(invalid)

    def test_planar_width_is_extra_data(self):
        square = four_site_gram_exact((1, 2, 1, 1, 2, 1), squared=True)
        lo, hi = square.cut_width_interval
        self.assertEqual((lo, hi), (1 + sp.sqrt(2)/2, 2))
        self.assertEqual(square.planar_width, hi)
        other = four_cut_gram_exact(square.cut_masses(lo))
        self.assertEqual(other.gram, square.gram)
        self.assertEqual(other.supplied_width, lo)
        self.assertEqual(other.planar_width, hi)
        self.assertEqual(four_site_gram_exact([0]*6).planar_width, 0)
        self.assertEqual(four_site_gram_exact([1, 2, 3, 1, 2, 1]).planar_width, 3)

    def test_cut_and_euclidean_feasibility(self):
        star = four_cut_gram_exact([1, 1, 1, 0, 0, 0, 0])
        self.assertEqual(star.cut_width_interval, (3, 3))
        self.assertFalse(star.realizable)
        nonmetric = four_site_gram_exact([3, 1, 1, 1, 1, 1])
        self.assertIsNone(nonmetric.cut_width_interval)
        with self.assertRaises(ValueError):
            nonmetric.cut_masses(3)

    def test_all_anchors(self):
        from itertools import permutations
        data = sp.ImmutableMatrix([[0, 1, 4, 9], [1, 0, 5, 10],
                                   [4, 5, 0, 13], [9, 10, 13, 0]])
        for order in permutations(range(4)):
            r = four_site_gram_exact(data.extract(order, order), squared=True)
            self.assertEqual(r.dimension, 3)
            self.assertEqual(r.determinant, 36)
