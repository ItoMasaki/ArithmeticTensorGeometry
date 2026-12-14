"""Independent integer checks for LiftBudgetCount, Pack and Gate."""
import unittest
from itertools import product


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


def lengths(s, g, level, planes, cut, width):
    # M=1, h=1. Preserve repeated plane indices even for equal exponents.
    if not g or s.bit_count() <= cut:
        yield 0
    elif level >= width:
        for t in subsets(s):
            if t.bit_count() < width:
                continue
            for u in subsets(s ^ t):
                for e in planes:
                    for tail in lengths(s ^ t ^ u, g - 1, level + e, planes, cut, width):
                        yield tail + 1


class BudgetTest(unittest.TestCase):
    def test_initial_routes(self):
        for b, g, planes, cut, w in product(range(5), range(4), ((), (-1, 1, 1)), (0, 1), (1, 2)):
            s = (1 << b) - 1
            routes = [j for t in subsets(s) for e in planes
                      for j in lengths(s ^ t, g, 1 + e, planes, cut, w)]
            self.assertLessEqual(len(routes), (2 + 2*g)**b * (1 + len(planes))**(g + 1))
            self.assertTrue(all(j*w <= b for j in routes))
        self.assertEqual(list(lengths(1, 1, 1, (0, 0), 0, 1)), [1, 1])

    def test_packing(self):
        for g, l, k, h in product(range(7), range(4), range(4), range(3)):
            b = max(1, l*(g+1))
            self.assertLessEqual(2**b * 2**(l*(min(g, b)+1)+b), 2**(3*b))
            self.assertLessEqual(h*b+(2*k+2)*(b+1), (h+4*k+4)*b)

    def test_gate_boundary(self):
        for r, d, h, beta in product((1, 2), (1, 3), (0, 2), (0, 1, 5)):
            n, p = 24*r, 16*r*d
            q = max(1, p*h, beta*p)
            for b in (p-1, p, p+1, 2*p):
                cut = b//p
                self.assertLessEqual(beta*b, q*(cut+1))
                a = 2**(3*b) * (2**(d*n))**(cut+h*b//q)
                self.assertLessEqual(a**(4*r), 2**(n*b))
