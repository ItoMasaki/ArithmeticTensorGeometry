"""Finite probe-transfer checks. Tree spans are model scores.

The two finite targets exercise the wire inequalities. They do not model
the full family of ordinary spectral spaces.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import unittest

from arithmetic_tensor_geometry import half_perimeter_exact


# The first four sites fit isometrically on the leaves of a star with
# radii 138, 276, 414, 36. The fifth point marks the first triangle edge.
POINTS = ((0, 0), (414, 0), (0, 552), (126, 120), (161, 0))
SITES = (0, 1, 2, 3)
U = SITES + (4,)
PAIRS = tuple(combinations(U, 2))
# Vertex 5 is the center. Vertex 4 subdivides the branch to leaf 1.
# Each tuple gives an edge length and the component away from the center.
CUTS = ((138, {0}), (253, {1}), (414, {2}), (36, {3}), (23, {1, 4}))


def distance(i, j):
    squared = sum((a - b)**2 for a, b in zip(POINTS[i], POINTS[j]))
    length = isqrt(squared)
    if length**2 != squared:
        raise ValueError("the fixture requires integer distances")
    return length


@lru_cache(None)
def plane_span(sites):
    return Fraction(half_perimeter_exact([POINTS[i] for i in sites]))


@lru_cache(None)
def tree_span(sites):
    return sum(length for length, side in CUTS if sites & side and sites - side)


def scores(word, span):
    shared = span(frozenset(word[:4]))
    wire = span(frozenset((word[0], word[3])))
    # A 12-bit label, and a 3-bit label accompanied by an independent wire.
    return 12 * shared, 3 * shared + wire


def wire_cost(word, span, pairs=PAIRS):
    # One binary wire per ordered pair of distinct sites.
    return 2 * sum(span(frozenset((word[i], word[j]))) for i, j in pairs)


def nonexpansive_maps(size, span):
    edges = [(i, j, distance(i, j)) for i, j in PAIRS]
    for word in product(range(size), repeat=len(U)):
        if all(span(frozenset((word[i], word[j]))) <= d for i, j, d in edges):
            yield word


class WireTransferTests(unittest.TestCase):
    def test_need_an_extra_site(self):
        original = tuple(combinations(SITES, 2))
        for i, j in original:
            self.assertEqual(distance(i, j), tree_span(frozenset((i, j))))
        self.assertEqual(plane_span(frozenset(SITES)), 828)
        self.assertEqual(tree_span(frozenset(SITES)), 864)
        self.assertEqual(wire_cost(U, plane_span, original), wire_cost(U, tree_span, original))
        # Every old wire retains its value, regardless of its multiplicity.
        self.assertGreater(scores(U, tree_span)[0], scores(U, plane_span)[0] + 1)

    def test_simultaneous_transfer(self):
        flat = scores(U, plane_span)
        original = wire_cost(U, plane_span)
        slack = Fraction(1, 2)
        # The marked point forces an extra loss on the tree image. One
        # copy fails on the 12-bit label even with this extra terminal.
        loss = original - wire_cost(U, tree_span)
        self.assertEqual(loss, 408)
        self.assertGreater(scores(U, tree_span)[0], flat[0] + slack + loss)
        for size, span, expected in ((len(U), plane_span, 189), (6, tree_span, 938)):
            words = list(nonexpansive_maps(size, span))
            self.assertEqual(len(words), expected)
            self.assertIn(U, words)
            for word in words:
                cost = wire_cost(word, span)
                self.assertLessEqual(cost, original)
                for value, bound, copies in zip(scores(word, span), flat, (2, 1)):
                    self.assertLessEqual(value + copies * cost, bound + slack + copies * original)
                    # Combine the two probe products without losing either bound.
                    self.assertLessEqual(value + 3 * cost, bound + slack + 3 * original)
