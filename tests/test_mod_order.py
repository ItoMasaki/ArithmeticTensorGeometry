"""Exact finite checks of modular comparison and the denominator penalty."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
import unittest


def close(x, bits):
    """Test the distance from x to the closest multiple of 2**bits."""
    step = 2**bits
    remainder = x % step
    return min(remainder, step - remainder) <= Q(1, step)


def down(x, bits):
    return Q(x * 2**bits // 1, 2**bits)


class ModularOrderTests(unittest.TestCase):
    def test_both_errors_through_a_composition(self):
        # Two sites, each coefficient of height h. Either extremal
        # coefficient magnifies one of the two error types.
        for d, h, a, b in product((2, 5), (1, 3), (0, 1), (1, 2)):
            count = 2**a * 2**b
            reserve = 2*h + b + a + d + 1
            outer = 2**(d+1) + Q(1, 2**(d+1))
            self.assertTrue(close(outer, d+1))

            def propagated(bits, coefficient):
                inner = 2**bits + Q(1, 2**bits)
                return count * coefficient**2 * inner

            for scale in (Q(2**h), Q(1, 2**h)):
                error = propagated(reserve, scale)
                self.assertTrue(close(error, d+1))
                self.assertTrue(close(outer + error, d))
                self.assertTrue(close(-outer - error, d))

            # One fewer bit on the inner error breaks the absolute bound.
            self.assertFalse(close(outer + propagated(reserve-1, Q(2**h)), d))
            # A single nonzero summand can lose both denominator budgets.
            self.assertFalse(close(Q(2**(d+2*h-1), 2**(2*h)), d))

    def test_round_after_powering(self):
        # Two rational covectors applied to the identity give a scalar 1.
        f = (Q(1, 3), Q(-2, 3))
        g = (Q(1, 5), Q(-7, 5))
        for n, c in product(range(1, 7), (1, 3)):
            # Two sites, coefficient exponent 1, input exponent 0,
            # and sum of input dimensions 4, as in Rel.of_rational.
            bits = (2 * (1+1) + 4 + c + 1) * n
            exact = rounded = Q(0)
            for word in product(range(2), repeat=n):
                x = prod(f[i] for i in word)
                y = prod(g[i] for i in word)
                u, v = down(x, bits), down(y, bits)
                for value, approx in ((x, u), (y, v)):
                    self.assertLessEqual(approx, value)
                    self.assertLess(value-approx, Q(1, 2**bits))
                    self.assertEqual((2**bits * approx).denominator, 1)
                    self.assertLessEqual(abs(approx), 2**n)
                exact += x*y
                rounded += u*v
            self.assertEqual(exact, 1)
            self.assertLessEqual(abs(rounded-exact), Q(1, 2**(c*n)))

    def test_copy_budget(self):
        for n, r in product(range(13), range(1, 5)):
            allowed = [m for m in range(isqrt(2**n)+1) if m**(2*r) <= 2**n]
            for first, second in product(allowed, repeat=2):
                self.assertLessEqual((first*second)**r, 2**n)
            self.assertGreater((max(allowed)+1)**(2*r), 2**n)
        # At the unsplit rate, both maps pass and their composition fails.
        self.assertLessEqual(4**2, 2**4)
        self.assertGreater((4*4)**2, 2**4)

    def test_separation_at_zero(self):
        for h in range(4):
            for k in range(-4**h, 4**h + 1):
                x = Q(k, 2**h)
                for n in (1, 2, 5):
                    self.assertEqual(close(x**n, (h+2)*n), x == 0)
            self.assertTrue(close(Q(1, 2**h), h))
            self.assertTrue(close(Q(2**h), h))

    def test_high_precision_rank_one_requires_exponential_denominator(self):
        # The high-precision diagonal example in the preprint.
        for base, m in product((2, 4, 6), range(1, 6)):
            size, step = 2**m, base**(m*m)
            h = m*m*(size-1)
            # Nonzero outer product, hence rank one in every dimension.
            u = [step**i for i in range(size)]
            v = [Q(1, step**j) for j in range(size)]
            self.assertEqual(u[0]*v[0], 1)
            for i, j in product(range(size), repeat=2):
                entry = u[i]*v[j]
                high = -entry if i > j else Q(0)
                low = -entry if i < j else Q(0)
                self.assertEqual(entry + high + low, int(i == j))
                self.assertEqual((high / step).denominator, 1)
                self.assertLessEqual(abs(low), Q(1, step))
                self.assertEqual((base**h * low).denominator, 1)
            # The top right entry forces exactly h denominator digits.
            self.assertEqual(v[-1].denominator, base**h)
            self.assertNotEqual((base**(h-1) * v[-1]).denominator, 1)
            self.assertGreaterEqual(2+h, size)
