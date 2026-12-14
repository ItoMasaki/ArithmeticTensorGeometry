"""Exact finite checks of the block expansions and the marked-rank obstruction."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
import unittest


def split(a, p, n, r):
    """Enumerate every word, grouping the high tail before the low tail."""
    keep = high = low = Q(0)
    for word in product((0, 1, 2), repeat=len(a)):
        term = prod((a, p, n)[letter][i] for i, letter in enumerate(word))
        if word.count(1) >= r:
            high += term
        elif word.count(2) >= r:
            low += term
        else:
            keep += term
    return keep, high, low


def nested(a, p, n, r):
    """Choose high positions, then low positions only in the complement."""
    indices = range(len(a))
    total = Q(0)
    for size in range(r):
        for high in combinations(indices, size):
            rest = [i for i in indices if i not in high]
            for count in range(r):
                for low in combinations(rest, count):
                    total += prod(p[i] for i in high) * prod(n[i] if i in low else a[i] for i in rest)
    return total


def rank(rows):
    """Exact pivot elimination for tiny rational matrices."""
    rows = [list(map(Q, row)) for row in rows]
    pivots = 0
    for j in range(len(rows[0])):
        for i, row in enumerate(rows):
            if row[j]:
                pivot = [x/row[j] for x in rows.pop(i)]
                rows = [[x - other[j]*y for x, y in zip(other, pivot)] for other in rows]
                pivots += 1
                break
    return pivots


class DiagonalLiftTests(unittest.TestCase):
    def test_ordinary_truncation(self):
        for b, d in product((3, 4, 6), (1, 2, 3)):
            n, c = 2, 3
            noise = [Q((-1)**i, 2**((c+2)*d*n)) for i in range(b)]
            a = [1-x for x in noise]
            keep, high, low = split(a, [0]*b, noise, b//d+1)
            self.assertEqual(high, 0)
            self.assertEqual(keep + low, 1)
            self.assertLessEqual(abs(low), Q(1, 2**(c*n*b)))

    def test_high_tail_without_magnitude_limit(self):
        for q, r, extra in product((2, 5), (1, 2, 3), (0, 250)):
            p = [(-1)**i * (i+1) * 2**(q+extra) for i in range(5)]
            keep, high, low = split([1-x for x in p], p, [0]*5, r)
            self.assertEqual(low, 0)
            self.assertEqual(keep + high, 1)
            self.assertNotEqual(high, 0)
            self.assertEqual(high % 2**(q*r), 0)

    def test_nested_mixed_budgets(self):
        for b, r, g in product((4, 5, 6), (2, 3), (9, 60)):
            q = 4
            c = q*r
            w = (c + (g+2)*b + r-1)//r
            self.assertGreaterEqual(w*r, c + (g+2)*b)
            p = [(-1)**i * 2**(g-1) for i in range(b)]
            noise = [Q((-1)**i, 2**(w+i)) for i in range(b)]
            a = [1-x-y for x, y in zip(p, noise)]
            self.assertTrue(all(x % 2**q == 0 and abs(x) <= 2**g for x in p))
            self.assertTrue(all(abs(x) <= 2**g for x in a))
            keep, high, low = split(a, p, noise, r)
            self.assertEqual(keep, nested(a, p, noise, r))
            self.assertEqual(keep + high + low, 1)
            self.assertEqual(high % 2**c, 0)
            self.assertNotEqual(low, 0)
            self.assertLessEqual(abs(low), Q(1, 2**c))

    def test_insufficient_mixed_precision(self):
        # Each small error passes the requested six bits in isolation.
        p = [2**10, -2**10, 0, 0]
        noise = [0, 0, Q(1, 2**11), Q(1, 2**11)]
        a = [1-x-y for x, y in zip(p, noise)]
        keep, high, low = split(a, p, noise, 2)
        self.assertEqual(keep + high + low, 1)
        self.assertEqual(high % 2**6, 0)
        self.assertEqual(low, Q(1+2**20, 2**22))
        self.assertGreater(min((1-keep) % 64, (keep-1) % 64), Q(1, 64))

    def test_copy_budgets(self):
        for layers, d, rate in product((1, 2), (1, 3), (1, 2)):
            n = 4*layers*rate
            cutoff = n*(d+1)
            for b in (cutoff-1, cutoff, 2*cutoff+1):
                r = b//cutoff
                # Count the subset choices with their coordinate expansions.
                choices = sum(
                    comb(b, i) * comb(b-i, j) * 2**(d*n*(i+j))
                    for i in range(r+1) for j in range((layers-1)*r+1)
                )
                # Fixed overhead and real-part conversion together cost b bits.
                copies = choices * 2**(b+b)
                budget = 2**(layers*(b+d*n*r) + 2*b)
                self.assertLessEqual(copies, budget)
                self.assertLessEqual(budget**rate, 2**(n*b))

    def test_full_shared_label_cuts(self):
        # The exact minor uses constant columns. Other columns may carry noise.
        for sites, d in product((2, 3, 4), (3, 5)):
            q = (4*d - 1).bit_length()
            self.assertLessEqual(4*d, 2**q)
            for site in range(sites):
                cols = list(product(range(d), repeat=sites-1))
                rows = []
                for i in range(d):
                    row = []
                    for col in cols:
                        key = col[:site] + (i,) + col[site:]
                        sign = (-1)**sum((j+1)*a for j, a in enumerate(key))
                        row.append(int(all(v == i for v in key)) + Q(sign, 2**q))
                    rows.append(row)
                minor = [[row[cols.index((j,)*(sites-1))] for j in range(d)] for row in rows]
                self.assertEqual(rank(minor), d)
                self.assertEqual(rank(rows), d)

    def test_selector_slack_at_boundary(self):
        # Exact integer form of log2(2+h) ≤ (k+1/(8r)) n.
        for k, r, n in product((0, 1, 3), (1, 2), (32, 63, 128)):
            slack = n//(8*r)
            h = 2**(k*n+slack)-2
            self.assertLessEqual((2+h)**(8*r), 2**((8*r*k+1)*n))
            self.assertGreater(2+h, 2**(k*n))
            self.assertLessEqual(slack*(8*r), n)
            self.assertLessEqual(2+h, 2**(k*n+slack+1))

    def test_minimum_selector_for_full_supports(self):
        # Compare the whole-bit formula to the first feasible alphabet embedding.
        for count in (1, 2, 3):
            for t, x in product(product(range(3), repeat=count), repeat=2):
                target = prod(2**i for i in t)
                supply = sum(2**i for i in x)
                needed = max(0, sum(t) - (supply.bit_length()-1))
                first = next(k for k in range(sum(t)+1) if target <= (2**k)*supply)
                self.assertEqual(needed, first)

    def test_marked_grid_counterexample(self):
        # Both possible entries of the large identity can be checked separately.
        for n, radix in product((6, 7, 12), (2, 3, 6)):
            h = n*n
            self.assertLess(2+h, 2**n)
            epsilon = Q(1, radix**h)
            self.assertEqual(epsilon * radix**h, 1)
            for entry in (0, 1):
                shifted = entry - epsilon
                self.assertNotEqual(shifted, 1)
                for rate in range(1, n+1):
                    self.assertLessEqual(abs(entry-shifted), Q(1, radix**(rate*n)))
            self.assertGreater(4**n, 2**n)

    def test_marked_rank_is_not_a_spectral_point(self):
        def marked(matrix):
            return rank([[int(x == 1) for x in row] for row in matrix])

        for n in (2, 3, 4):
            dim = 2**n
            identity = [[int(i == j) for i in range(dim)] for j in range(dim)]
            epsilon = Q(1, 2**(n*n))
            perturbed = [[x-epsilon for x in row] for row in identity]
            self.assertEqual(marked(identity), dim)
            self.assertLess(marked(perturbed), marked([[1]])**n)
            self.assertEqual(rank(perturbed), dim)


if __name__ == "__main__":
    unittest.main()
