"""Independent exact checks of the signed planes and recursive error accounting."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import unittest


def subsets(s):
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(s, k))


def planes(x, D, H, m):
    """Return (signed exponent, integer digit), with the closed endpoint rule."""
    y = abs(x) / Q(D)**H
    assert y <= 1
    for j in range(1, m + 1):
        z, y = divmod(y * D, 1)
        if z:
            yield H - j, -z if x < 0 else z


class RadixTests(unittest.TestCase):
    def test_signed_and_endpoint(self):
        for D, H, m in product((2, 3, 10), (0, 3), (0, 1, 8)):
            for t in range(-31, 32):
                x = Q(t, 31) * D**H
                digits = list(planes(x, D, H, m))
                self.assertTrue(all(-m <= e <= H and abs(z) <= D for e, z in digits))
                y = sum(Q(D)**e * z for e, z in digits)
                self.assertLessEqual(abs(y), abs(x))
                self.assertLessEqual(abs(y-x), Q(D)**(H-m))

    def test_high_quotient_and_cutoff(self):
        for D, M, q in product((2, 6), range(1, 6), (1, 3)):
            rows = []
            for z, p in [(7, -10**100-9), (-4, 7**65+1)]:
                row = [(0, z)]
                for i in range(M):
                    p, digit = divmod(p, D)
                    row.append((i+q, digit))
                row.append((M+q, p))
                rows.append(row)
            kept = sum(D**(e+f)*u*v for (e,u),(f,v) in product(*rows) if e+f < M)
            x = (7 + D**q*(-10**100-9)) * (-4 + D**q*(7**65+1))
            self.assertEqual((x-kept) % 2**M, 0)

    def test_recursive_and_roundoff(self):
        D, M, r, H, m = 2, 3, 2, 10, 20
        Z = [2, -3, 1, -1]
        N = [Q(i, 16) for i in (1, -1, -1, 1)]
        A = [z-n for z,n in zip(Z,N)]
        seen = set()
        lattice, retained, errors = [], [], []

        def visit(d, u, s, depth):
            self.assertLessEqual(depth, 2)
            scale = Q(D)**d * u
            x = scale * prod(N[i] for i in s)
            if not s:
                seen.add("keep")
                retained.append(x)
            elif d < M + 4*(r-1):
                seen.add("discard")
                errors.append(abs(x))
            else:
                seen.add("return")
                for t in subsets(s):
                    a = prod(-A[i] for i in t)
                    if len(t) < r:
                        y = scale * a * prod(Z[i] for i in s-t)
                        self.assertEqual(y % D**M, 0)
                        lattice.append(y)
                        continue
                    for q in subsets(s-t):
                        group = a * prod(A[i] for i in q)
                        rem = s-t-q
                        approx = Q(0)
                        for e, z in planes(group, D, H, m):
                            approx += Q(D)**e * z
                            visit(d+e, u*z, rem, depth+1)
                        errors.append(abs(scale*(group-approx)*prod(N[i] for i in rem)))
                        if group != approx:
                            seen.add("round")

        for d in (6, 7, 13):
            lattice.clear()
            retained.clear()
            errors.clear()
            visit(d, -3, frozenset(range(4)), 0)
            exact = -3 * Q(D)**d * prod(N)
            self.assertLessEqual(abs(exact-sum(lattice)-sum(retained)), sum(errors))
        self.assertEqual(seen, {"keep", "discard", "return", "round"})
