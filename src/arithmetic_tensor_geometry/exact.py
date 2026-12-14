"""Exact planar geometry and analytic Gaussian cut integration."""

from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations

import numpy as np
import sympy as sp

from .linear import _is_integer
from .product import SharedIndex, _GroupedProduct, _integer

Point = tuple[sp.Expr, sp.Expr]


def exact_number(value, *, symbolic=False) -> sp.Expr:
    """Accept finite real expressions. Preserve the bits of any input float."""
    if _is_integer(value):
        return sp.Integer(int(value))
    if isinstance(value, (float, np.floating, Fraction, Decimal)):
        try:
            return sp.Rational(*value.as_integer_ratio())
        except (ValueError, OverflowError) as exc:
            raise ValueError("expected a finite real constant") from exc
    if isinstance(value, sp.Expr) and (symbolic or value.is_number):
        if value.is_real is True and value.is_finite is True:
            return value.xreplace({f: sp.Rational(f) for f in value.atoms(sp.Float)})
    if symbolic:
        raise ValueError("coordinates must be finite and real")
    raise ValueError("supply finite real constants without free variables or strings")


def sign(expr) -> int:
    """Refuse ambiguous orderings rather than rounding coordinates to float."""
    if expr.is_zero:
        return 0
    if expr.is_positive:
        return 1
    if expr.is_negative:
        return -1
    result = sp.sign(sp.simplify(expr))
    if result in (-1, 0, 1):
        return int(result)
    raise ValueError("the sign of a symbolic expression could not be determined")


def evaluate(expr, digits: int = 50) -> sp.Expr:
    """Evaluate a real constant to the requested number of significant decimal digits.

    Use extra working digits for nearly cancelling rational terms, in
    particular log(1 + 2**-b). Precision is local to this call.
    """
    digits = _integer(digits, "digits")
    # An exact expression near a logarithmic boundary may have unknown
    # is_real/is_finite assumptions. Check the computed value in that case.
    if isinstance(expr, sp.Expr) and expr.is_number and not expr.has(sp.Float):
        value = expr
    else:
        value = exact_number(expr)
    bits = max(
        (max(abs(int(r.p)).bit_length(), int(r.q).bit_length())
         for r in value.atoms(sp.Rational)),
        default=0,
    )
    work = digits + bits // 3 + 20
    result = value.evalf(work, maxn=work * 3, strict=True)
    if result.is_real is not True or result.is_finite is not True:
        raise ValueError("the evaluated expression must be finite and real")
    # Asking a deferred Max/Min for is_zero can itself force a low-precision
    # comparison. Its branch was already chosen at working precision above.
    if result.is_zero and not value.has(sp.Max, sp.Min) and value.is_zero is False:
        raise ArithmeticError("insufficient precision to resolve a nonzero result")
    return result.evalf(digits, strict=True)


def log2_exact(x) -> sp.Expr:
    """Keep powers of two integral without factoring large alphabet sizes."""
    if _is_integer(x) and x > 0:
        n = int(x)
        if n & (n - 1) == 0:
            return sp.Integer(n.bit_length() - 1)
        return sp.expand_log(sp.log(n)) / sp.log(2)
    return sp.log(x) / sp.log(2)


def _compare(a: Point, b: Point) -> int:
    return sign(a[0] - b[0]) or sign(a[1] - b[1])


def _points(points) -> tuple[Point, ...]:
    try:
        result = tuple(
            (exact_number(x, symbolic=True), exact_number(y, symbolic=True))
            for x, y in points
        )
    except TypeError as exc:
        raise ValueError("expected pairs of finite real coordinates") from exc
    if not result:
        raise ValueError("at least one point is required")
    return result


def exact_points(points) -> tuple[Point, ...]:
    result = _points(points)
    ordered = sorted(result, key=cmp_to_key(_compare))
    if any(_compare(a, b) == 0 for a, b in zip(ordered, ordered[1:])):
        raise ValueError("group all labels at the same point into one site")
    return result


def distance(a: Point, b: Point) -> sp.Expr:
    return sp.sqrt((a[0] - b[0])**2 + (a[1] - b[1])**2)


def convex_hull_exact(points) -> tuple[Point, ...]:
    """Counterclockwise extreme vertices, with collinear boundary points removed."""
    ordered = sorted(_points(points), key=cmp_to_key(_compare))
    unique = [ordered[0]]
    for p in ordered[1:]:
        if _compare(unique[-1], p):
            unique.append(p)
    if len(unique) <= 2:
        return tuple(unique)

    def chain(sequence):
        hull = []
        for x, y in sequence:
            while len(hull) >= 2:
                (ax, ay), (bx, by) = hull[-2:]
                if sign((bx - ax) * (y - ay) - (by - ay) * (x - ax)) > 0:
                    break
                hull.pop()
            hull.append((x, y))
        return hull[:-1]

    return tuple(chain(unique) + chain(reversed(unique)))


def half_perimeter_exact(points) -> sp.Expr:
    """A segment contributes its length, a single site contributes zero."""
    hull = convex_hull_exact(points)
    return sp.Add(*(distance(hull[i - 1], p) for i, p in enumerate(hull))) / 2


def diameter_exact(points) -> sp.Expr:
    pairs = combinations(convex_hull_exact(points), 2)
    return sp.Max(sp.S.Zero, *(distance(a, b) for a, b in pairs))


def gaussian_cut_cost(points: tuple[Point, ...], cut_rank) -> sp.Expr:
    """Integrate the log cut ranks of a shared product or abelian code in 2D.

    Appendix A reduces by polar coordinates and complement symmetry to
    1/2 times the integral over a half-turn of the weighted projection gaps.
    The ordering can change only for rays (1,t) normal to a pair difference.
    """
    if len(points) < 2:
        return sp.S.Zero
    slopes = [
        (x2 - x1) / (y1 - y2)
        for (x1, y1), (x2, y2) in combinations(points, 2) if sign(y1 - y2)
    ]
    rays = [(sp.S.Zero, -sp.S.One)]
    for t in sorted(slopes, key=cmp_to_key(lambda a, b: sign(a - b))):
        if len(rays) == 1 or sign(t - rays[-1][1]):
            rays.append((sp.S.One, t))
    rays.append((sp.S.Zero, sp.S.One))

    # An antiderivative of the rotating unit vector is (sin θ, -cos θ).
    def primitive(x, y):
        length = sp.sqrt(x * x + y * y)
        return y / length, -x / length

    weights = {}
    total = sp.S.Zero
    for start, end in zip(rays, rays[1:]):
        # Pick any interior direction. Opposite endpoints occur for a horizontal line.
        u, v = start[0] + end[0], start[1] + end[1]
        if not u:
            u = sp.S.One
        projections = [u * x + v * y for x, y in points]
        order = sorted(
            range(len(points)),
            key=cmp_to_key(lambda i, j: sign(projections[i] - projections[j])),
        )
        ax, ay = primitive(*start)
        bx, by = primitive(*end)
        left = set()
        for i, j in zip(order, order[1:]):
            left.add(i)
            key = frozenset(left)
            if key not in weights:
                weights[key] = log2_exact(cut_rank(key))
            x, y = points[i]
            xx, yy = points[j]
            total += weights[key] * ((xx - x) * (bx - ax) + (yy - y) * (by - ay))
    return sp.expand_mul(total / 2)


@dataclass(frozen=True)
class ExactSharedProduct(_GroupedProduct):
    """Shared indices with exact coordinates and symbolic lengths."""

    points: tuple[Point, ...]
    indices: tuple[SharedIndex, ...]

    def __post_init__(self):
        object.__setattr__(self, "points", exact_points(self.points))
        self._validate_indices()

    def cost_exact(self) -> sp.Expr:
        """Exact half-perimeter formula, collecting repeated labels first."""
        return sp.Add(*(
            count * half_perimeter_exact(self.points[i] for i in index.sites)
            * log2_exact(index.dimension)
            for index, count in Counter(self.indices).items() if index.dimension > 1
        ))

    def cost(self, digits: int = 50) -> sp.Expr:
        return evaluate(self.cost_exact(), digits)

    def projected_cost_exact(self) -> sp.Expr:
        """Independent evaluation by analytic integration of log cut ranks."""
        return gaussian_cut_cost(self.points, self.cut_rank)
