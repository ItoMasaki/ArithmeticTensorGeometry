"""Exact checks on the four-site Euclidean outer approximation."""

import unittest
from fractions import Fraction
from random import Random

from arithmetic_tensor_geometry._region import chord_height, region_vertices


class RegionVerticesTests(unittest.TestCase):
    def test_outward_rounding(self):
        for r in (0, Fraction(1, 7), Fraction(1, 2), Fraction(13, 16), 1):
            previous = 0
            for bits in (0, 1, 8, 64, 160):
                height = chord_height(r, bits)
                self.assertLessEqual(previous, height)
                self.assertLessEqual(height**2, 8 * r * (1 - r))
                self.assertLess(8 * r * (1 - r), (height + Fraction(1, 1 << bits))**2)
                previous = height

    def test_boundary_and_ties(self):
        half = Fraction(1, 2)
        for order in range(3):
            full = region_vertices(order, 0, 1, 32)
            self.assertEqual(len(full), 7)
            for i in range(2):
                self.assertEqual(full[5 + i][4 + (order + i) % 3], 1)
            self.assertEqual(region_vertices(order, 0, 0, 32), full[:6])
            self.assertEqual(region_vertices(order, 0, half, 0)[:6], full[:6])
            tied = region_vertices(order, half, half, 0)
            self.assertEqual(len(tied), 10)
            self.assertEqual(tied[5][0], half)
            self.assertEqual(tied[9][4 + (order + 2) % 3], Fraction(1, 7))
            for v in full + tied:
                self.assertTrue(all(isinstance(x, Fraction) and x >= 0 for x in v))
                self.assertEqual(sum(v), 1)

    def test_interior_reconstruction(self):
        rng = Random(86)
        for order in range(3):
            for _ in range(12):
                left, right = sorted(Fraction(x, 16) for x in rng.sample(range(1, 16), 2))
                t = Fraction(rng.randrange(1, 20), 20)
                r = (1 - t) * left + t * right
                sources = [rng.randrange(1, 20) for _ in range(5)]
                total = sum(sources)
                m = Fraction(total * rng.randrange(1, 11), 20)
                self.assertLessEqual(8 * m**2 * r * (1 - r), total**2)
                target = sources[:4] + [Fraction(sources[4], 4)] * 3
                target[4 + order] += m * (1 - r)
                target[4 + (order + 1) % 3] += m * r

                # Spend the required amount proportionally across the five
                # sources, then put unused mass on the five base vertices.
                vertices = region_vertices(order, left, right, 24)
                norms = [1] * 4 + [Fraction(3, 4)]
                heights = [chord_height(x, 24) for x in (left, right)]
                unused = total - m * ((1 - t) * heights[0] + t * heights[1])
                shares = [Fraction(s, total) for s in sources]
                weights = [unused * s * n for s, n in zip(shares, norms)]
                for factor, height in zip((1 - t, t), heights):
                    weights.extend(m * factor * s * (1 + height * n) for s, n in zip(shares, norms))
                self.assertEqual(len(vertices), len(weights))
                self.assertGreaterEqual(min(weights), 0)
                self.assertEqual(sum(weights), sum(target))
                for j, expected in enumerate(target):
                    self.assertEqual(sum(w * v[j] for w, v in zip(weights, vertices)), expected)
