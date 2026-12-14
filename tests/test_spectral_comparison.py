"""Exact examples for scalar descent, uniform copy counts and cut tests."""

from itertools import product
from math import prod
import unittest


# Gaussian integers represented by powers of i. The two columns of the
# local map are (1, i) and (1, -i), chosen by the shared source bit.
def real_part(exponent):
    return (1, 0, -1, 0)[exponent % 4]


def target(x):
    """Power of the real tensor whose slices are diag(2,-2) and [[0,-2],[-2,0]]."""
    return prod((2, 0, -2, 0)[sum(row)] for row in zip(*x))


def code(u, v):
    pairs = tuple(zip(u, v))
    return tuple(pairs.count(pair) for pair in product(range(2), repeat=2))


def phase(counts):
    # Exponents for local input/output pairs 00, 01, 10, 11 are 0, 0, 1, -1.
    return counts[2] - counts[3]


def descended(x, source):
    # Source diagonal words contribute only when all three local indicators
    # accept the same tuple of codes. Group them before projecting at site 0.
    counts = {}
    for v in source:
        branch = tuple(code(u, v) for u in x)
        counts[branch] = counts.get(branch, 0) + 1
    return sum(m * real_part(sum(map(phase, branch))) for branch, m in counts.items())


def fixed_copies(x, source):
    # Pair each source word v with its complement. Their local vectors are
    # conjugates. Four real rank-one terms recover twice the real part.
    total = 0
    for v in source:
        if v[0]:
            continue
        exponents = [sum(a * (1-2*b) for a, b in zip(u, v)) for u in x]
        a, b, c = map(real_part, exponents)
        p, q, r = (real_part(e-1) for e in exponents)
        total += 2 * (a*b*c - a*q*r - p*b*r - p*q*c)
    return total


def cut_rank(support, site):
    """Exact flattening rank for a sparse three-site 0/1 tensor."""
    rest = sorted({u[:site]+u[site+1:] for u in support})
    basis = {}
    for v in sorted({u[site] for u in support}):
        row = [int(w[:site]+(v,)+w[site:] in support) for w in rest]
        for j, pivot in sorted(basis.items()):
            row = [pivot[j]*a - row[j]*b for a, b in zip(row, pivot)]
        if any(row):
            basis[next(j for j, x in enumerate(row) if x)] = row
    return len(basis)


class SpectralComparisonTests(unittest.TestCase):
    def test_descend_powers_with_one_projection(self):
        for n in range(4):
            words = list(product(range(2), repeat=n))
            codes = {code(u, v) for u in words for v in words}
            self.assertLessEqual(len(codes)**3, (n+1)**12)
            for x in product(words, repeat=3):
                self.assertEqual(descended(x, words), target(x))

        # Projecting each local coefficient first would erase i*i = -1.
        x = ((1,), (1,), (0,))
        wrong = sum(prod(real_part(phase(code(u, v))) for u in x) for v in [(0,), (1,)])
        self.assertEqual(wrong, 0)
        self.assertEqual(target(x), -2)

    def test_two_copies_independent_of_power(self):
        for n in range(1, 4):
            words = list(product(range(2), repeat=n))
            # Four rank-one terms per conjugate pair fit exactly two copies
            # of the size-2 diagonal power, hence also two of the size-3 one.
            self.assertEqual(4*(len(words)//2), 2*2**n)
            for x in product(words, repeat=3):
                self.assertEqual(fixed_copies(x, words), target(x))

    def test_one_strict_cut_does_not_certify_comparison(self):
        left = {(i, i, 0) for i in range(2)}
        right = {(0, i, i) for i in range(3)}
        a = [cut_rank(left, i) for i in range(3)]
        b = [cut_rank(right, i) for i in range(3)]
        self.assertEqual(a, [2, 2, 1])
        self.assertEqual(b, [1, 3, 3])
        self.assertLess(a[2], b[2])
        # The first cut forbids every fixed copy budget at a large enough power.
        for copies in (1, 2, 3, 8, 31):
            n = copies.bit_length()
            self.assertGreater(a[0]**n, copies * b[0]**n)


if __name__ == "__main__":
    unittest.main()
