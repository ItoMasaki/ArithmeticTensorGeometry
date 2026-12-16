"""Exact comparison of four-site Euclidean widths with a single balanced cut."""

from itertools import permutations
import unittest

import sympy as sp

from arithmetic_tensor_geometry import (
    ExactFourSiteBound,
    four_site_bound_exact,
    half_perimeter_exact,
)


class FourEuclideanTests(unittest.TestCase):
    def check_widths(self, points):
        bound = four_site_bound_exact(points)
        self.assertIsInstance(bound, ExactFourSiteBound)
        self.assertEqual(bound.scale, half_perimeter_exact(points))
        self.assertGreaterEqual(bound.factor, 1)
        self.assertLessEqual(bound.factor, sp.sqrt(2))
        self.assertEqual(sp.expand(sum(bound.tree_weights) - bound.scale), 0)
        for weight in bound.singleton_weights + bound.balanced_weights + bound.tree_weights:
            self.assertGreaterEqual(weight, 0)

        cuts = [({i}, w) for i, w in enumerate(bound.singleton_weights)]
        cuts.extend(({0, i}, w) for i, w in zip(bound.order[1:], bound.balanced_weights))
        for mask in range(16):
            sites = {i for i in range(4) if mask & (1 << i)}
            with self.subTest(points=points, sites=sites):
                width = half_perimeter_exact(points[i] for i in sites) if sites else 0
                reconstructed = sum(w for cut, w in cuts if sites & cut and sites - cut)
                self.assertEqual(sp.expand(reconstructed - width), 0)
                tree = bound.tree_width(sites)
                self.assertGreaterEqual(sp.expand(width - tree), 0)
                self.assertGreaterEqual(sp.expand(bound.factor * tree - width), 0)
        return bound

    def test_square(self):
        bound = self.check_widths(((0, 0), (1, 0), (1, 1), (0, 1)))
        self.assertEqual(bound.order, (0, 1, 3, 2))
        self.assertEqual(bound.balanced_weights, (sp.sqrt(2) - 1, sp.sqrt(2) - 1, 0))
        self.assertEqual(bound.factor, sp.sqrt(2))
        self.assertEqual(bound.tree_weights, (sp.S.Half,) * 4 + (0,))
        for diagonal in ((0, 2), (1, 3)):
            self.assertEqual(bound.tree_width(diagonal), 1)

    def test_rectangle(self):
        bound = self.check_widths(((0, 0), (3, 0), (3, 4), (0, 4)))
        self.assertEqual(bound.opposite_sums, (6, 8, 10))
        self.assertEqual(bound.balanced_cut, (0, 1))
        self.assertEqual(bound.balanced_weights, (2, 1, 0))
        self.assertEqual(bound.tree_weights, (sp.Rational(3, 2),) * 4 + (1,))
        self.assertEqual(bound.factor, sp.Rational(5, 4))

    def test_coincident_and_collinear(self):
        bound = self.check_widths(((1, 2),) * 4)
        self.assertEqual(bound.factor, 1)
        self.assertEqual(bound.tree_weights, (0,) * 5)
        bound = self.check_widths(((5, 0), (1, 0), (-2, 0), (0, 0)))
        self.assertEqual(bound.factor, 1)
        self.assertEqual(bound.tree_weights, (4, 0, 2, 0, 1))

    def test_repeated_rational_point(self):
        bound = self.check_widths(((0, 0), (sp.Rational(3, 2), 0), (0, 2), (0, 0)))
        self.assertEqual(bound.balanced_cut, (0, 3))
        self.assertEqual(bound.factor, 1)
        self.assertEqual(bound.tree_width((0, 3)), 0)
        self.assertEqual(bound.balanced_weights, (sp.S.Half, 0, 0))

    def test_equilateral_triangle_with_center(self):
        h = sp.sqrt(3)
        bound = self.check_widths(((0, 0), (2, 0), (1, h), (1, h / 3)))
        self.assertEqual(bound.balanced_weights, (2 * h / 3 - 1,) * 3)
        self.assertEqual(bound.factor, sp.Rational(4, 3))

    def test_interior_point_under_all_permutations(self):
        # Distances from (0, 7) to the three vertices are all 25.
        for points in permutations(((-24, 0), (24, 0), (0, 32), (0, 7))):
            with self.subTest(points=points):
                bound = self.check_widths(points)
                self.assertEqual(bound.opposite_sums, (65, 65, 73))
                self.assertEqual(bound.balanced_weights, (5, 5, 1))
                self.assertEqual(bound.factor, sp.Rational(17, 15))
                self.assertEqual(bound.singleton_weights[points.index((0, 7))], 0)

    def test_intersecting_diagonal_loads(self):
        square = four_site_bound_exact(((0, 0), (1, 0), (1, 1), (0, 1)))
        # Reuse the diagonal demand from the Hamming square comparison.
        self.assertEqual(
            sp.expand(square.crossing_penalty([((0, 2), 9), ((1, 3), 512)])),
            18 * sp.sqrt(2) - 18,
        )
        # In this order the diagonals have labels 01 and 23.
        rectangle = four_site_bound_exact(((0, 0), (3, 4), (3, 0), (0, 4)))
        boundary = [((), 1), ((0,), 3), ((1, 2), 10), (range(4), 15)]
        demands = boundary + [((1, 0), 2), ((0, 1, 2), 3), ((0, 1), 1)]
        self.assertEqual(rectangle.crossing_penalty(demands), 0)
        # Gap 2 and loads 9/2, 5. Full and boundary terms cost nothing extra.
        self.assertEqual(rectangle.crossing_penalty(iter(demands + [((2, 3), 5)])), 9)
        self.assertEqual(rectangle.crossing_penalty(demands + [((1, 2, 3), 1)]), 1)
        self.assertEqual(rectangle.crossing_penalty([]), 0)

    def test_invalid_inputs(self):
        points = ((0, 0), (1, 0), (0, 1))
        x = sp.Symbol("x", real=True)
        for invalid in ((), points, points * 2, points + ((1,),),
                        points + ((sp.oo, 0),), points + ((x, 1),)):
            with self.subTest(points=invalid), self.assertRaises(ValueError):
                four_site_bound_exact(invalid)
        bound = four_site_bound_exact(points + ((1, 1),))
        for sites in ((-1,), (4,), (0, 0), (1.0,), (False, 2)):
            with self.subTest(sites=sites), self.assertRaises(ValueError):
                bound.tree_width(sites)
        interior = four_site_bound_exact(((-24, 0), (24, 0), (0, 32), (0, 7)))
        with self.assertRaises(ValueError):
            interior.crossing_penalty([])
        for invalid in (((1, 1), 1), ((0, 2), -1), ((0, 3), True), ((1, 3), 2.5)):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                bound.crossing_penalty([invalid])
