"""Rational outer bounds for four-site Euclidean cut distributions."""

from fractions import Fraction
from math import isqrt


def chord_height(r: Fraction, precision: int) -> Fraction:
    """Round sqrt(8*r*(1-r)) down to a multiple of 2**-precision."""
    square = 8 * r * (1 - r)
    scaled = (square.numerator << (2 * precision)) // square.denominator
    return Fraction(isqrt(scaled), 1 << precision)


def region_vertices(
    order: int, left: Fraction, right: Fraction, precision: int
) -> tuple[tuple[Fraction, ...], ...]:
    """Generate normalized rays in cut order 0, 1, 2, 3, 01, 02, 03.

    Rotate the balanced coordinates by order to obtain a, b, c with
    c lightest. Write (a-c, b-c) = m*(1-r, r). Over [left, right],
    the chord between the rounded heights lower bounds the required
    (sum of singleton masses + 4*c) per unit m. At either endpoint,
    each of the five sources can alone supply this requirement.
    """
    a = 4 + order
    b = 4 + (order + 1) % 3
    # Each source contributes one unit of singleton mass or 4*c.
    sources = [tuple(Fraction(i == j) for i in range(7)) for j in range(4)]
    sources.append((Fraction(0),) * 4 + (Fraction(1, 4),) * 3)

    def normalize(ray):
        total = sum(ray)
        return tuple(x / total for x in ray)

    vertices = [normalize(source) for source in sources]
    for r in (left, right):
        height = chord_height(r, precision)
        for source in sources:
            ray = [height * x for x in source]
            ray[a] += 1 - r
            ray[b] += r
            vertices.append(normalize(ray))
    return tuple(dict.fromkeys(vertices))
