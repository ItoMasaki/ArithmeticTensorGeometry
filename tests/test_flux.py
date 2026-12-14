"""Independent planar checks of chamber poles and the boundary copying cost."""

import unittest
from fractions import Fraction
from itertools import product
from math import fsum, log2

from arithmetic_tensor_geometry import half_perimeter, half_perimeter_exact


SITES = ((0, 0), (3, 0), (0, 4))
NORMALS = ((1, 0), (0, 1), (3, -4))
# Counterclockwise unit rays on the three tie lines of the 3-4-5 triangle.
RAYS = ((1, 0), (Fraction(4, 5), Fraction(3, 5)), (0, 1),
        (-1, 0), (Fraction(-4, 5), Fraction(-3, 5)), (0, -1))


def dot(x, y):
    return x[0] * y[0] + x[1] * y[1]


def integral(left, right):
    # Integrate (cos t, sin t) dt/2 over one chamber. The positive
    # projection of a unit segment has integral one under this convention.
    return (Fraction(right[1] - left[1], 2), Fraction(left[0] - right[0], 2))


def pole(g):
    # Common dilation 6 exceeds the largest terminal norm (4).
    return tuple(6 * sum(n[i] if dot(g, n) > 0 else -n[i] for n in NORMALS)
                 for i in (0, 1))


DIRECTIONS = tuple(integral(a, b) for a, b in zip(RAYS, RAYS[1:] + RAYS[:1]))
POLES = tuple(map(pole, DIRECTIONS))
ORDERS = tuple(sorted(range(3), key=lambda i: dot(g, SITES[i])) for g in DIRECTIONS)


def increment(h, sites, bits, readers):
    def cost(j, point):
        old = [(h * u + point[0], h * v + point[1]) for u, v in POLES]
        new = [((h + 1) * u, (h + 1) * v)
               for (u, v), incoming in zip(POLES, readers) if j in incoming]
        return half_perimeter(old + new) - half_perimeter(old)

    return fsum(r * cost(j, sites[j]) for j, r in enumerate(bits))


class FluxTests(unittest.TestCase):
    def test_chamber_poles(self):
        self.assertEqual(len(set(POLES)), 6)
        self.assertEqual(tuple(map(sum, zip(*DIRECTIONS))), (0, 0))
        for g, v in zip(DIRECTIONS, POLES):
            self.assertTrue(all(dot(n, g) != 0 for n in NORMALS))
            self.assertEqual(dot(v, g), 6 * sum(abs(dot(n, g)) for n in NORMALS))
            self.assertTrue(all(dot(v, g) > dot(w, g) for w in POLES if w != v))
            self.assertGreater(dot(v, g) ** 2, 4 ** 2 * dot(g, g))
        width = sum(dot(v, g) for v, g in zip(POLES, DIRECTIONS))
        self.assertEqual(width, 84)
        self.assertEqual(half_perimeter_exact(POLES), width)
        # Directions on a wall must be excluded from strict maximization.
        for ray in RAYS:
            scores = [dot(v, ray) for v in POLES]
            self.assertEqual(scores.count(max(scores)), 2)

    def check_limit(self, sites, bits, readers, capacity, flux):
        for incoming in readers:
            self.assertAlmostEqual(sum(bits[j] for j in incoming), capacity)
        direct = fsum(bits[j] * float(dot(sites[j], g))
                      for incoming, g in zip(readers, DIRECTIONS) for j in incoming)
        self.assertAlmostEqual(direct, flux)
        target = capacity * half_perimeter(POLES) - direct
        # Check approach on this family, without assuming a universal rate.
        gaps = [increment(h, sites, bits, readers) - target for h in (4, 64, 1024, 16384)]
        self.assertGreater(gaps[0], 1)
        self.assertTrue(all(0 < later < earlier for earlier, later in zip(gaps, gaps[1:])))
        self.assertLess(gaps[-1], 0.007)

    def test_same_parity_support_opposite_fluxes(self):
        # Any two coordinates determine an even-parity word. Reading the
        # two bottom sites instead of the two top sites reverses the flux.
        words = [w for w in product(range(2), repeat=3) if sum(w) % 2 == 0]
        for sign in (1, -1):
            readers = [order[1:] if sign == 1 else order[:2] for order in ORDERS]
            for i, j in readers:
                self.assertEqual(len({(w[i], w[j]) for w in words}), 4)
            self.check_limit(SITES, (1, 1, 1), readers, 2, sign * 6)

    def test_unequal_legs(self):
        # A ternary shared label on the triangle and a dimension-four
        # label on the hypotenuse. Their determining legs can be colocated.
        bits = (log2(3),) * 3 + (2, 2)
        readers = [(order[-1], 2 + next(i for i in reversed(order) if i in (1, 2)))
                   for order in ORDERS]
        self.check_limit(SITES + SITES[1:], bits, readers, log2(12), 6 * log2(3) + 2 * 5)
