"""Certified widths of rational triangular frames without refactoring a Gram matrix."""

from fractions import Fraction
from itertools import combinations
from math import lcm

import sympy as sp

from ._gram_bounds import half_perimeter_bounds, tetrahedron_bounds
from .exact import convex_hull_exact

_PAIRS = tuple(combinations(range(4), 2))


def _tetrahedron(a, b, c, d, e, f, squares, bits):
    # Face normals opposite vertices 1, 2, 3 are cyclic cross products
    # of the three rays from vertex 0. Closing the surface gives normal 0.
    # Reversing orientation changes all signs and preserves their cosines.
    n1 = (c*f, -b*f, b*e - c*d)
    n2 = (0, f*a, -e*a)
    n3 = (0, 0, a*c)
    normals = (tuple(-sum(row) for row in zip(n1, n2, n3)), n1, n2, n3)
    norms = tuple(sum(t*t for t in n) for n in normals)

    # In lexicographic pair order the complementary pairs run backwards.
    terms = tuple(
        (square, sum(u*v for u, v in zip(normals[i], normals[j])), norms[i] * norms[j])
        for square, (i, j) in zip(squares, reversed(_PAIRS))
    )
    return tetrahedron_bounds(terms, bits)


def _flat_hull(a, b, c, d, e):
    if not a:
        # Vertices 0 and 1 coincide. A degenerate triangle also works.
        return 0, 2, 3
    if not c:
        # The first three vertices are collinear even if f is nonzero.
        xs = (0, a, b)
        return xs.index(min(xs)), xs.index(max(xs)), 3
    # The triangular determinant a*c*f vanishes, so f is zero.
    points = ((0, 0), (a, 0), (b, c), (d, e))
    return tuple(points.index(p) for p in convex_hull_exact(points))


def frame_bounds(
    x: tuple[Fraction, ...], bits: int
) -> tuple[tuple[Fraction, ...], Fraction, Fraction]:
    """Return squared lengths in order 01,02,03,12,13,23 and raw width bounds.

    The rays from 0 are (a,0,0), (b,c,0), (d,e,f) for x = (a,b,c,d,e,f).
    Clear denominators once so rank, hull and face normals use integers.
    Only lengths need rescaling. The absolute width span is at most 2**-bits.
    """
    scale = lcm(*(v.denominator for v in x))
    a, b, c, d, e, f = (v.numerator * (scale // v.denominator) for v in x)
    squares = tuple(sp.Rational(n, scale**2) for n in (
        a*a, b*b + c*c, d*d + e*e + f*f,
        (a-b)**2 + c*c, (a-d)**2 + e*e + f*f, (b-d)**2 + (c-e)**2 + f*f,
    ))
    if a and c and f:
        lo, hi = _tetrahedron(a, b, c, d, e, f, squares, bits)
    else:
        hull = _flat_hull(a, b, c, d, e)
        edges = dict(zip(_PAIRS, squares))
        boundary = tuple(edges[tuple(sorted((hull[i-1], j)))] for i, j in enumerate(hull))
        lo, hi = half_perimeter_bounds(boundary, bits)
    return tuple(map(Fraction, squares)), Fraction(lo), Fraction(hi)
