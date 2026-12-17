"""Four-site Gaussian widths and the geometric choice of total cut mass."""

import unittest
from itertools import combinations, permutations

import sympy as sp

from arithmetic_tensor_geometry import four_cut_gram_exact, four_site_gram_exact


PAIRS = tuple(combinations(range(4), 2))
UNIT = 3 * sp.acos(-sp.Rational(1, 3)) / sp.pi


class GaussianWidthTests(unittest.TestCase):
    def check_bounds(self, profile, bits):
        lo, hi = profile.gaussian_width_bounds(bits)
        self.assertIsInstance(lo, sp.Rational)
        self.assertIsInstance(hi, sp.Rational)
        self.assertLessEqual(lo, hi)
        self.assertLessEqual(hi - lo, sp.Rational(1, 2**bits))
        return lo, hi

    def test_regular_tetrahedron(self):
        r = four_site_gram_exact([1]*6)
        self.assertEqual(r.gaussian_width, UNIT)
        self.assertIsNone(r.matches_gaussian_width)
        self.assertFalse(r.gaussian_width.has(sp.Float))
        masses = (UNIT - sp.Rational(3, 2),)*4 + (2 - UNIT,)*3
        self.assertEqual(r.geometric_cut_masses, masses)
        self.assertIs(four_cut_gram_exact(masses).matches_gaussian_width, True)
        for w in (sp.Rational(3, 2), sp.Rational(7, 4), sp.Integer(2)):
            other = four_cut_gram_exact(r.cut_masses(w))
            self.assertTrue(other.realizable)
            self.assertEqual(other.gaussian_width, UNIT)
            self.assertIs(other.matches_gaussian_width, False)

    def test_interval_does_not_prove_equality(self):
        r = four_site_gram_exact([1]*6)
        lo, hi = self.check_bounds(r, 128)
        self.assertLess(sp.Rational(18245203439081781894, 10**19), lo)
        self.assertLess(hi, sp.Rational(18245203439081781895, 10**19))
        near = four_cut_gram_exact(r.cut_masses((lo + hi) / 2))
        self.assertIsNone(near.matches_gaussian_width)

    def test_right_tetrahedron_and_relabeling(self):
        # Three right angles at the origin. The fourth face is perpendicular
        # to (6, 3, 2), of norm 7, so its outward cosines are all negative.
        squares = sp.ImmutableMatrix([[0, 1, 4, 9], [1, 0, 5, 10],
                                      [4, 5, 0, 13], [9, 10, 13, 0]])
        expected = (3*sp.pi + sum(sp.sqrt(k) * sp.acos(-sp.Rational(n, 7))
                                  for k, n in ((5, 2), (10, 3), (13, 6)))) / (2*sp.pi)
        for order in permutations(range(4)):
            r = four_site_gram_exact(squares.extract(order, order), squared=True)
            self.assertEqual(r.gaussian_width, expected)
        for scale in (sp.Rational(1, 17), sp.Integer(10)**40):
            r = four_site_gram_exact(scale**2 * squares, squared=True)
            self.assertEqual(sp.expand_mul(r.gaussian_width - scale*expected), 0)
            lo, hi = self.check_bounds(r, 160)
            self.assertGreater((scale*expected - lo).evalf(100), 0)
            self.assertGreater((hi - scale*expected).evalf(100), 0)

    def test_independent_outward_normals(self):
        # This skew tetrahedron also has an acute exterior angle.
        points = list(map(sp.Matrix, [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, -1, 1)]))
        squares = [(points[i] - points[j]).dot(points[i] - points[j]) for i, j in PAIRS]
        r = four_site_gram_exact(squares, squared=True)
        normals = []
        for i in range(4):
            x, y, z = (p for j, p in enumerate(points) if i != j)
            n = (y-x).cross(z-x)
            normals.append((-n if n.dot(points[i]-x) > 0 else n) / n.norm())
        total = 0
        for (i, j), length2 in zip(PAIRS, squares):
            a, b = (n for k, n in enumerate(normals) if k != i and k != j)
            total += sp.sqrt(length2) * sp.acos(a.dot(b))
        self.assertEqual(sp.simplify(r.gaussian_width - total / (2*sp.pi)), 0)
        lo, hi = self.check_bounds(r, 96)
        self.assertGreater((r.gaussian_width - lo).evalf(60), 0)
        self.assertGreater((hi - r.gaussian_width).evalf(60), 0)

    def test_planar_and_collapsed(self):
        for squares, width in (
                ([0]*6, 0), ([1, 4, 9, 1, 4, 1], 3), ([0, 9, 16, 9, 16, 25], 6),
                ([1, 2, 1, 1, 2, 1], 2),      # square
                ([9, 16, 2, 25, 5, 10], 6),  # one point strictly inside a triangle
                ([9, 16, 1, 25, 4, 17], 6)):  # one point on its boundary
            r = four_site_gram_exact(squares, squared=True)
            self.assertEqual(r.gaussian_width, width)
            self.assertEqual(self.check_bounds(r, 32), (width, width))
            self.assertEqual(r.geometric_cut_masses, r.cut_masses(width))
            self.assertIs(four_cut_gram_exact(r.geometric_cut_masses).matches_gaussian_width, True)
        square = four_site_gram_exact([1, 2, 1, 1, 2, 1], squared=True)
        other = four_cut_gram_exact(square.cut_masses(square.cut_width_interval[0]))
        self.assertIs(other.matches_gaussian_width, False)
        line = four_site_gram_exact([2, 8, 18, 2, 8, 2], squared=True)
        lo, hi = self.check_bounds(line, 80)
        self.assertLess(lo**2, 18)
        self.assertGreater(hi**2, 18)

    def test_rank_boundary(self):
        eps = sp.Rational(1, 10**50)
        # Move one corner of the unit square by eps in the third direction.
        for h2, dim in ((eps**2, 3), (0, 2), (-eps**2, None)):
            r = four_site_gram_exact([1, 2, 1+h2, 1, 2+h2, 1+h2], squared=True)
            self.assertEqual(r.dimension, dim)
            if dim is None:
                self.assertIsNone(r.gaussian_width)
                self.assertIsNone(r.gaussian_width_bounds())
            else:
                lo, hi = self.check_bounds(r, 180)
                self.assertLess(hi, 2 + 2*eps)
                self.assertGreater(lo, 2 - 2*eps)
                self.assertFalse(r.gaussian_width.has(sp.Float))

    def test_infeasible_and_invalid_bounds(self):
        r = four_cut_gram_exact([1, 1, 1, 0, 0, 0, 0])
        self.assertIsNone(r.gaussian_width)
        self.assertIsNone(r.geometric_cut_masses)
        self.assertIsNone(r.gaussian_width_bounds())
        self.assertIs(r.matches_gaussian_width, False)
        s = four_site_gram_exact([sp.sqrt(2)]*6, squared=True)
        self.assertEqual(s.gaussian_width, sp.root(2, 4)*UNIT)
        with self.assertRaises(ValueError):
            s.gaussian_width_bounds()
        for invalid in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                r.gaussian_width_bounds(invalid)
