"""Independent exact checks of four-site elimination with both arithmetic errors."""
from fractions import Fraction
from itertools import product
from math import prod
import unittest

from arithmetic_tensor_geometry import ExactSharedProduct, SharedIndex, SharedProduct


SQUARE = ((0, 0), (1, 0), (1, 1), (0, 1))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def height(x, h):
    return abs(x) <= 2**h and (x * 2**h).denominator == 1


def largest_witness(rows):
    candidates = product((-1, 0, 1), repeat=len(rows[0]))
    return max((v for v in candidates if all(dot(v, f) == 0 for f in rows)),
               key=lambda v: sum(map(abs, v)))


class MixedPartitionTests(unittest.TestCase):
    def test_mixed_path(self):
        labels = [SharedIndex((0, 1), 4), SharedIndex((1, 2), 2), SharedIndex((2, 3), 4)]
        for cls in (SharedProduct, ExactSharedProduct):
            path = cls(SQUARE, labels).power(10)
            bound = path.mixed_partition_lower_bound
            self.assertEqual(bound(height=0, precision=0), 0)
            self.assertEqual(bound(height=0, precision=1), 1)
            # q = 40 falls one bit short of testing all ten common bits.
            self.assertEqual(bound(height=0, precision=40), 19)
            self.assertEqual(bound(height=0, precision=41), 34)
            self.assertEqual(bound(height=10, precision=41), 21)
            self.assertEqual(bound(height=10, precision=100), 21)
            self.assertEqual(path.partition_rank_bounds(), (1024, 1024))
            self.assertEqual(path.power(0).mixed_partition_lower_bound(height=0, precision=1), 1)

    def test_mixed_alphabets_and_inputs(self):
        labels = [SharedIndex(range(4), 1023), SharedIndex((0,), 2**100)]
        bound = SharedProduct(SQUARE, labels).mixed_partition_lower_bound
        self.assertEqual(bound(height=0, precision=100), 19)
        # With 256 common bits the exact integer ceiling exceeds float precision.
        large = SharedProduct(SQUARE, [SharedIndex(range(4), 2**256)])
        r = large.mixed_partition_lower_bound(height=1, precision=1025)
        self.assertLess((r-1) * 771, 2**256)
        self.assertGreaterEqual(r * 771, 2**256)
        for bad in (-1, False, 1.5):
            with self.assertRaises(ValueError):
                bound(height=bad, precision=0)
            with self.assertRaises(ValueError):
                bound(height=0, precision=bad)
        with self.assertRaisesRegex(ValueError, "four sites"):
            SharedProduct(SQUARE[:3], []).mixed_partition_lower_bound(height=0, precision=1)

    def test_unbounded_height_one_term(self):
        # On a common alphabet, one factor can encode a different power of
        # the modulus at each letter. Both error types are then necessary.
        d, q = 5, 13
        scale = 2**q
        f = [scale**a for a in range(d)]
        self.assertFalse(height(f[-1], 0))
        high_seen = low_seen = False
        for a, b, c, e in product(range(d), repeat=4):
            g = Fraction(int(b == c == e), scale**e)
            error = int(a == b == c == e) - f[a] * g
            if a > e:
                self.assertEqual(error % scale, 0)
                high_seen |= error != 0
            else:
                self.assertLessEqual(abs(error), Fraction(1, scale))
                low_seen |= error != 0
        self.assertTrue(high_seen and low_seen)

    def test_uncovered_coordinates(self):
        # An odd number of equal nonzero entries forces an omitted coordinate.
        # In the second example, the first three binary places are forced out.
        for h, rows, expected in [
            (0, [(1,) * 7 + (0,)], 7),
            (2, [(1, 2, 4, 8, 8, 8, 8, 8)], 4),
            (1, [(1, 2, 1, 2), (-1, 1, -1, 1)], 4),
            (1, [(1, 2, 4, 0), (0, 0, 0, 1)], 0),
        ]:
            d = len(rows[0])
            factors = [[Fraction(t, 2**h) for t in row] for row in rows]
            self.assertTrue(all(height(t, h) for row in factors for t in row))
            v = largest_witness(rows)
            self.assertTrue(all(dot(v, f) == 0 for f in factors))
            self.assertEqual(sum(map(abs, v)), expected)
            outside = [a for a in range(d) if v[a] == 0]
            # Any collision would extend v by a disjoint ternary vector.
            codes = {tuple(dot(u, [f[a] for a in outside]) for f in factors)
                     for u in product((0, 1), repeat=len(outside))}
            self.assertEqual(len(codes), 2**len(outside))
            self.assertLessEqual(len(outside), len(rows) * (2*h + (d-1).bit_length() + 1))

    def test_seven_term_mixed_decomposition(self):
        p, q = 2, 9
        d, scale = 2**p, 2**q
        v = largest_witness([(1,) * d])
        self.assertEqual(set(v), {-1, 1})

        # Four diagonal terms, two high errors and one low error. The left
        # factors have height zero. No bound is imposed on the right factors.
        def factors(z, i, j, k):
            return {
                (0,): (1, -scale * (10 + i*j*k)),
                (1,): (int(i == 0), int(z == j == k == 0)),
                (2,): (int(j == 1), int(z == i == k == 1)),
                (3,): (int(k == 2), int(z == i == j == 2)),
                (0, 1): (int(z == i == 3), int(j == k == 3)),
                (0, 2): (v[z] * (-1)**j, -scale * (1 + i + k)),
                (0, 3): (v[z] * (-1)**k, Fraction(-1, scale)),
            }

        left, right = {}, {}
        for i, j, k in product(range(d), repeat=3):
            terms = [factors(z, i, j, k) for z in range(d)]
            x = [int(z == i == j == k) for z in range(d)]
            y = [sum(a*b for a, b in t.values()) for t in terms]
            high = [scale * (10 + i*j*k + v[z] * (-1)**j * (1+i+k)) for z in range(d)]
            low = [Fraction(v[z] * (-1)**k, scale) for z in range(d)]
            for z in range(d):
                self.assertEqual(x[z], y[z] + high[z] + low[z])
                self.assertNotEqual(high[z], 0)
                self.assertTrue(all(height(a, 0) for a, _ in terms[z].values()))
            self.assertEqual(dot(v, x), v[i] * int(i == j == k))
            self.assertNotEqual(dot(v, high), 0)
            self.assertEqual(dot(v, high) % scale, 0)
            self.assertEqual(abs(dot(v, low)), Fraction(1, 2**(q-p)))
            self.assertEqual(dot(v, x), dot(v, y) + dot(v, high) + dot(v, low))

            # Factor each surviving product into a singleton and its complement.
            for side in terms[0]:
                f, g = zip(*(t[side] for t in terms))
                direct = dot(v, [a*b for a, b in zip(f, g)])
                if side == (0,):
                    self.assertEqual(direct, 0)
                    continue
                a, b = (dot(v, f), g[0]) if 0 in side else (f[0], dot(v, g))
                axis = side[-1] - 1
                key = (i, j, k)
                self.assertEqual(left.setdefault((side, key[axis]), a), a)
                self.assertEqual(right.setdefault((side, key[:axis] + key[axis+1:]), b), b)
                self.assertTrue(height(a, p))
                self.assertEqual(a*b, direct)
        self.assertEqual(len(left), 6*d)
        self.assertEqual(max(map(abs, left.values())), 2**p)
        self.assertLess(d**3, 2**(q-p))

    def test_sparse_obstruction(self):
        # At D=256, seven height-zero terms are below the certified budget.
        # Give each canonical side a factor killed by a signed probe. Only
        # sixteen four-tuples can contribute to the resulting contraction.
        p, h, q = 8, 0, 33
        d, scale = 2**p, 2**q
        cuts = [(0,), (1,), (2,), (3,), (0, 1), (0, 2), (0, 3)]
        self.assertLess(len(cuts) * (2*h + 3*p + 1), d)
        self.assertGreater(q, 4*p)
        keys = list(product(*[(0, i+1) for i in range(4)]))
        weights = [prod(1 if a == 0 else -1 for a in x) for x in keys]
        for side in cuts:
            values = []
            for x in keys:
                f = (-1)**sum(x[i] // (i+2) for i in side)
                g = Fraction(1 + sum(x[i] for i in range(4) if i not in side), 3)
                self.assertTrue(height(f, h))
                values.append(f*g)
            self.assertEqual(dot(weights, values), 0)
        diagonal = [int(len(set(x)) == 1) for x in keys]
        self.assertEqual(dot(weights, diagonal), 1)
        # The closest multiple of scale to one is zero.
        self.assertLess(Fraction(sum(map(abs, weights)), scale), 1)

    def test_precision_boundary_for_contraction(self):
        # At q = 4p the contracted low error alone can reach one.
        for p in (0, 1, 2):
            d = 2**p
            weights = [(-1)**sum(x) for x in product(range(d), repeat=4)]
            for q in (4*p, 4*p+1):
                low = [Fraction(w, 2**q) for w in weights]
                self.assertEqual(dot(weights, low), Fraction(1, 2**(q-4*p)))
