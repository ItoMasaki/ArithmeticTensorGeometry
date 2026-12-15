"""Exact finite checks for integer annihilators and their span."""
from itertools import product
from math import prod
import unittest

from sympy import Matrix, Rational


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def code(u, columns):
    """Shift each subset sum by the total negative magnitude of its column."""
    return tuple(sum(max(z if bit else -z, 0) for bit, z in zip(u, column))
                 for column in columns)


class SmallAnnihilatorTests(unittest.TestCase):
    def check_family(self, d, h, columns):
        # columns are 2^h times the rational one-variable factors.
        r = len(columns)
        bound = 2 ** (2 * h)
        for column in columns:
            self.assertEqual(len(column), d)
            self.assertTrue(all(abs(z) <= bound for z in column))
        f = Matrix(d, r, lambda a, j: Rational(columns[j][a], 2 ** h))
        annihilators = [v for v in product((-1, 0, 1), repeat=d)
                        if all(dot(v, column) == 0 for column in columns)]
        span = Matrix(annihilators) if d else Matrix.zeros(0, 0)
        self.assertTrue((span * f).is_zero_matrix)
        pivots = span.rref()[1]
        s = d - len(pivots)
        self.assertLessEqual(f.rank(), s)

        # The nonpivot coordinates give independent classes in the quotient.
        images = set()
        restricted = set()
        basis_coordinates = [i for i in range(d) if i not in pivots]
        reduced_columns = [tuple(c[i] for i in basis_coordinates) for c in columns]
        shifts = tuple(sum(max(-z, 0) for z in column) for column in columns)
        for u in product((0, 1), repeat=d):
            key = code(u, columns)
            self.assertEqual(key, tuple(dot(u, c) + b for c, b in zip(columns, shifts)))
            self.assertTrue(all(0 <= k <= d * bound for k in key))
            images.add(key)
            if all(u[i] == 0 for i in pivots):
                small_key = code([u[i] for i in basis_coordinates], reduced_columns)
                self.assertTrue(all(0 <= k <= s * bound for k in small_key))
                self.assertNotIn(small_key, restricted)
                restricted.add(small_key)
        self.assertEqual(len(restricted), 2 ** s)
        self.assertLessEqual(2 ** s, len(images))
        self.assertLessEqual(len(images), (d * bound + 1) ** r)
        self.assertLessEqual(2 ** s, (s * bound + 1) ** r)
        self.assertLessEqual(s, r * (2 * h + d.bit_length()))
        self.assertLessEqual(s, 2 * r * (2 * h + max(0, r - 1).bit_length() + 1))
        ceil_log = max(0, d - 1).bit_length()
        self.assertLessEqual(s, r * (2 * h + ceil_log + 1))
        return s

    def test_all_signed_two_by_two(self):
        columns = list(product((-1, 0, 1), repeat=2))
        for pair in product(columns, repeat=2):
            with self.subTest(pair=pair):
                self.check_family(2, 0, pair)

    def test_empty_and_zero(self):
        self.assertEqual(self.check_family(0, 0, [()]), 0)
        self.assertEqual(self.check_family(4, 1, []), 0)
        self.assertEqual(self.check_family(4, 0, [(0,) * 4]), 0)

    def test_signed_dyadic_families(self):
        self.assertEqual(self.check_family(6, 0, [(1,) * 6]), 1)
        self.check_family(6, 1, [(4, -4, 1, -1, 2, 3), (-3, 2, -2, 4, 1, -4)])
        self.check_family(5, 2, [(16, -16, -7, 7, 0)])

    def test_ternary_kernel_can_be_strictly_smaller(self):
        # A single column of binary place values has matrix rank one.
        # No two binary subset sums coincide, so its ternary kernel is zero.
        self.assertEqual(self.check_family(5, 2, [(1, 2, 4, 8, 16)]), 5)

    def test_extension_by_zero(self):
        # Pin a private three-valued label on the first axis.
        # The shared bit has two readings. Other coordinates of the
        # full factor can be arbitrary, even outside the pinned image.
        chosen = (0, 3)
        f = (1, 9, -1, 1, 2, 3)
        v = (1, -1)
        lifted = tuple(dict(zip(chosen, v)).get(i, 0) for i in range(6))
        self.assertEqual(dot(lifted, f), 0)
        self.assertEqual(sum(lifted[i] * v[j] * int(i // 3 == j)
                             for i, j in product(range(6), range(2))), 2)
        self.assertEqual(sum(a * a for a in v), 2)

    def test_mixed_triangle_contraction(self):
        # Each site reads two incident 3-bit edge labels. At height one,
        # one slice per direction costs less than one normalized unit.
        d, h = 64, 1
        budget = 3 * Rational(2 * h + (d - 1).bit_length() + 1, d)
        self.assertLess(budget, 1)
        factors, probes = [], []
        for i in range(3):
            z = [(a + i) % 9 - 4 for a in range(d)]
            z[i + 1] = z[0]
            f = [Rational(a, 2 ** h) for a in z]
            u = [int(a == 0) - int(a == i + 1) for a in range(d)]
            self.assertEqual(dot(u, f), 0)
            factors.append(f)
            probes.append(u)

        def contract(tensor):
            # All other triples have zero weight.
            return sum(prod(probes[i][x[i]] for i in range(3)) * tensor(x)
                       for x in product((0, 1), (0, 2), (0, 3)))

        def demand(x):
            return int(all(x[i] % 8 == x[(i + 1) % 3] // 8 for i in range(3)))

        def mixed(x):
            return sum(factors[i][x[i]] * (1 + x[(i + 1) % 3] * x[(i + 2) % 3])
                       for i in range(3))

        self.assertNotEqual(mixed((0, 0, 0)), 0)
        self.assertEqual(contract(mixed), 0)
        self.assertEqual(contract(demand), 1)
