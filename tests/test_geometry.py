import math
import random
import unittest

from arithmetic_tensor_geometry.geometry import (
    convex_hull,
    diameter,
    half_perimeter,
    normalize_points,
)


class GeometryTests(unittest.TestCase):
    def test_normalization_keeps_site_order_and_multiplicity(self):
        points = ((2, 1), (0, 3), (2, 1))
        result = normalize_points(iter(points))
        self.assertEqual(result, points)
        self.assertTrue(all(isinstance(x, float) for p in result for x in p))

    def test_invalid_placements(self):
        for bad in [
            [],
            [0, 1],
            [(1,)],
            [(0, 1, 2)],
            [(0, math.nan)],
            [(math.inf, 0)],
            ["12"],
            [b"12"],
            [(0, 1j)],
        ]:
            with self.subTest(points=bad), self.assertRaises(ValueError):
                normalize_points(bad)

    def test_point_and_collinear_sites(self):
        point = [(3, 4)] * 2
        self.assertEqual(convex_hull(point), ((3, 4),))
        self.assertEqual(half_perimeter(point), 0)
        self.assertEqual(diameter(point), 0)
        line = [(6, 8), (3, 4), (0, 0), (3, 4)]
        self.assertEqual(convex_hull(line), ((0, 0), (6, 8)))
        self.assertEqual(half_perimeter(line), 10)
        self.assertEqual(diameter(line), 10)

    def test_equilateral_triangle(self):
        points = [(0, 0), (1, 0), (0.5, math.sqrt(3) / 2)]
        self.assertAlmostEqual(half_perimeter(points), 1.5)
        self.assertAlmostEqual(diameter(points), 1.0)

    def test_rectangle_excludes_edge_and_interior_sites(self):
        corners = ((0, 0), (3, 0), (3, 4), (0, 4))
        points = [(0, 1), (2, 3), (3, 0), (2, 4), *reversed(corners)]
        self.assertEqual(convex_hull(points), corners)
        self.assertEqual(half_perimeter(points), 7)
        self.assertEqual(diameter(points), 5)

    def test_orientation_is_preserved_at_extreme_scales(self):
        for side in (1e-200, 1e200):
            with self.subTest(side=side):
                square = ((0, 0), (side, 0), (side, side), (0, side))
                self.assertEqual(convex_hull(reversed(square)), square)
                self.assertEqual(half_perimeter(square) / side, 2)

    def test_random_placements_against_all_pairs_and_similarity(self):
        rng = random.Random(123)
        for size in range(1, 20):
            points = [(rng.randrange(-8, 9), rng.randrange(-8, 9)) for _ in range(size)]
            expected = max(math.dist(p, q) for p in points for q in points)
            self.assertEqual(diameter(points), expected)
            moved = [(14 - 2 * y, 7 + 2 * x) for x, y in points]
            self.assertAlmostEqual(half_perimeter(moved), 2 * half_perimeter(points))
