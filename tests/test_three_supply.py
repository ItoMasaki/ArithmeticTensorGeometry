"""Exact checks of three-site supply powers, tag extraction and prices."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod
import unittest


SITES = (1, 2, 4)  # Supports are bit masks.


def width(support, masses):
    return sum(m for i, m in zip(SITES, masses) if i & support and support & ~i)


class ThreeSupplyTests(unittest.TestCase):
    def test_all_selectors_with_repeated_supports(self):
        # Two one-bit branches have the same support. Each branch
        # permutation retains all four length-two selector strings.
        tags = list(product(permutations((0, 1)), product(range(2), repeat=2)))

        def rows(site, support):
            for tag, (word, selectors) in enumerate(tags):
                values = (0, 1) if site & support else (None,)
                for data in product(values, repeat=2):
                    yield tag, data, tuple((x, i, data[i]) for x, i in zip(selectors, word))

        for support in range(8):
            accepted = 0
            for keys in product(*(rows(i, support) for i in SITES)):
                indices, data, readings = zip(*keys)
                target = len(set(indices)) == 1 and len({v for v in data if v[0] is not None}) <= 1
                # Even when the support is empty the selectors must match.
                source = all(len({(x, i) for x, i, _ in col}) == 1 and
                             len({v for _, _, v in col if v is not None}) <= 1
                             for col in zip(*readings))
                self.assertEqual(source, target)
                accepted += source
            self.assertEqual(accepted, 8 * (4 if support else 1))

    def test_dominant_type_and_mixed_budget(self):
        # Include an empty label, repeated supports and a zero-width edge.
        left = ((0, 4), (3, 4), (5, 4), (6, 4), (3, 0), (7, 0))
        p = len(left)
        right = ((7, 1), (5, 2), (2, 1), (0, 1))
        axes = [2 * sum(2**x if i & s else 1 for s, x in right) for i in SITES]
        b = sum(axes)
        for n in range(1, 5):
            groups = Counter(tuple(sorted(w)) for w in product(range(p), repeat=n))
            self.assertLessEqual(len(groups), (n + 1)**p)
            for j, masses in product((0, 1, 10), ((1, 2, 1), (0, 4, 0))):
                H = j + p + sum(t for _, t in left)
                delta = sum(masses)
                prices = [t * width(s, masses) for s, t in left]
                self.assertTrue(all(a % delta == 0 for a in prices))
                rates = [a // delta for a in prices]
                base = 2**j * sum(2**r for r in rates)

                def mass(w):
                    return groups[w] * 2**(j*n + sum(rates[i] for i in w))

                self.assertEqual(sum(map(mass, groups)), base**n)
                word = max(groups, key=mass)
                d = j*n + groups[word].bit_length() - 1
                self.assertLessEqual(2**d, groups[word] * 2**(j*n))
                self.assertLess(groups[word] * 2**(j*n), 2**(d + 1))
                selected = [(7, d)] + [left[i] for i in word]
                total = sum(t for _, t in selected)
                self.assertLessEqual(total, H*n)
                value = 2**(d + sum(rates[i] for i in word))
                self.assertLessEqual(base**n, 2 * (n + 1)**p * value)
                dims = [prod(2**t for s, t in selected if i & s and s & ~i)
                        for i in SITES]
                self.assertEqual(prod(D**m for D, m in zip(dims, masses)), value**delta)
                q = 3*H*n + 1
                self.assertLessEqual(q, (3*H + 1)*n)
                self.assertLess(prod(dims), 2**q)
                for K in (0, 3*n + 1):
                    for D, axis in zip(dims, axes):
                        height = K + (axis**n - 1).bit_length()
                        loss = 2*height + (D - 1).bit_length() + 1
                        self.assertLessEqual(loss, 2*(K + b*n) + H*n + 1)

    def test_same_menu_obstruction(self):
        edges = (3, 6, 5)
        left, right = (4, 4, 4), (16, 16, 24)
        # Every line has a spanning edge. At unit equilateral widths
        # the last branch alone exceeds the same upper bound.
        upper = 2**10 * sum(2**t for t in left)
        self.assertLess(upper, 2**min(right))
        self.assertLess(upper, 2**(right[-1]*2 // 3))

        masses = (1, 2, 1)
        widths = [width(s, masses) for s in edges]
        self.assertEqual(widths, [3, 3, 2])

        def base(bits, selector):
            rates = [Fraction(x*w, sum(masses)) for x, w in zip(bits, widths)]
            self.assertTrue(all(r.denominator == 1 for r in rates))
            return 2**selector * sum(2**int(r) for r in rates)

        a, b = base(left, 10), base(right, 0)
        self.assertEqual((a, b), (20480, 12288))
        self.assertGreater(a, b)
