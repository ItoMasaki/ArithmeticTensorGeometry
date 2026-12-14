"""Independent exact checks of the depth-uniform tail estimates."""
from fractions import Fraction
from itertools import product
from math import comb
import unittest


def scalar_expansion(b, g, q, modulus_bits, cut):
    """Expand Z=8 as A+N with N=2^-q, processing at least one site per return."""
    noise = Fraction(1, 2**q)
    kept, lattice, dropped = [], [], []

    def planes(size):
        # Exact product of size copies of A=2^3-2^-q. Equal shifts are
        # collected by multiplicity, with at most 2^b labels before grouping.
        for j in range(size+1):
            yield 3*(size-j)-q*j, (-1)**j * comb(size, j)

    def walk(s, shift, coeff, depth):
        scale = coeff * Fraction(2)**shift
        if s <= cut:
            kept.append(scale * noise**s)
        elif shift < modulus_bits:
            dropped.append((depth, scale * noise**s))
        else:
            if depth >= g:
                raise AssertionError("insufficient recursion depth")
            # N^s=(Z-A)^s. The all-Z branch vanishes modulo 2^M.
            lattice.append(scale * 8**s)
            for t in range(1, s+1):
                for u in range(s-t+1):
                    ways = (-1)**t * comb(s, t) * comb(s-t, u)
                    for e, v in planes(t+u):
                        walk(s-t-u, shift+e, coeff*ways*v, depth+1)

    for t in range(b+1):
        for e, v in planes(t):
            walk(b-t, e, comb(b, t)*v, 0)
    return kept, lattice, dropped


class TailPrecisionTests(unittest.TestCase):
    def test_nonzero_discard_at_multiple_levels(self):
        b, q, m, cut = 4, 32, 2, 1
        for g in range(b, 8):
            kept, lattice, dropped = scalar_expansion(b, g, q, m, cut)
            self.assertTrue(all(x % 2**m == 0 for x in lattice))
            self.assertGreaterEqual(len({j for j, v in dropped if v}), 2)
            error = 8**b - sum(kept) - sum(lattice)
            self.assertEqual(error, sum(v for _, v in dropped))
            self.assertNotEqual(error, 0)
            # Unit digits, no local rounding. Charge the initial b bits once.
            tau = Fraction(2**(m+b), 2**(q*(cut+1)))
            bound = (2+2*g)**b * (1+2**b)**(g+1) * tau
            self.assertLessEqual(abs(error), sum(abs(v) for _, v in dropped))
            self.assertLessEqual(sum(abs(v) for _, v in dropped), bound)
            self.assertLessEqual(bound, Fraction(1, 2**b))

    def test_remaining_positions_recurrence(self):
        for width in (0, 1, 5):
            costs = [1]*7
            for g in range(5):
                for s, value in enumerate(costs):
                    self.assertLessEqual(value, (1+2*g)**s * (1+width)**g)
                # Include every pair of disjoint subsets and a unit rounding
                # error, even for branches that the actual recursion kills.
                costs = [sum(comb(s, t)*comb(s-t, u)*(1+width*costs[s-t-u])
                             for t in range(s+1) for u in range(s-t+1))
                         for s in range(len(costs))]

    def test_fixed_precision_at_budget_boundary(self):
        # Equality in both arms of pay, changing depth with q fixed.
        h0, d, c, a, depth_bits, amp = 2, 3, 2, 4, 5, 6
        target = c+a+depth_bits+1
        q = 2 * (2*h0+2+d+target)
        for g in range(1, 16):
            b = 2*(g+1)
            cut = b//2-1
            mass = b+2*(g+1)+d*b
            discard = Fraction(2**(2*h0*b+mass), 2**(q*(cut+1)))
            rounding = Fraction(2**(amp*b), 2**((amp+target)*b))
            self.assertEqual(discard, rounding)
            bound = Fraction(1, 2**((c+a)*b))
            self.assertEqual(2**((depth_bits+1)*b)*max(discard, rounding), bound)
            self.assertGreater(2**((depth_bits+1)*b)*discard*2**(cut+1), bound)

    def test_wide_signed_residues(self):
        for g, b, m in product((1, 3), (1, 2), (0, 1, 7)):
            size = 2+2*g
            keys = list(product(range(size), repeat=b))
            for count in (len(keys)-1, len(keys)):
                values = [(-1)**i * (2**90+i) for i in range(count)]
                slots = [v % 2**m for v in values] + [0]*(len(keys)-count)
                self.assertTrue(all(0 <= v < 2**m for v in slots))
                for x, v in zip(keys, values):
                    result = sum(a for y, a in zip(keys, slots) if x == y)
                    self.assertEqual(v, (v // 2**m)*2**m + result)
