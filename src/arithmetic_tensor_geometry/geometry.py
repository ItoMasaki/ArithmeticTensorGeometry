"""Planar convex hulls and the length conventions for shared indices."""

from collections.abc import Iterable
from fractions import Fraction
from itertools import combinations
from math import dist, fsum, isfinite

Point = tuple[float, float]
Points = Iterable[Iterable[float]]


def normalize_points(points: Points) -> tuple[Point, ...]:
    """Convert a nonempty placement to finite float pairs, preserving order and repeats."""
    result = []
    try:
        for pair in points:
            if isinstance(pair, (str, bytes)):
                raise ValueError
            x, y = pair
            if isinstance(x, (str, bytes)) or isinstance(y, (str, bytes)):
                raise ValueError
            point = (float(x), float(y))
            if not all(map(isfinite, point)):
                raise ValueError
            result.append(point)
    except (ValueError, TypeError, OverflowError) as exc:
        raise ValueError("each point must contain two finite real coordinates") from exc
    if not result:
        raise ValueError("at least one point is required")
    return tuple(result)


def convex_hull(points: Points) -> tuple[Point, ...]:
    """Return extreme vertices counterclockwise, starting at the least (x, y)."""
    ordered = sorted(set(normalize_points(points)))
    if len(ordered) <= 2:
        return tuple(ordered)

    # Exact orientation for the input floats, even at very small or large scales.
    exact = [(Fraction(x), Fraction(y)) for x, y in ordered]

    def chain(indices: Iterable[int]) -> list[int]:
        hull = []
        for i in indices:
            x, y = exact[i]
            while len(hull) >= 2:
                ax, ay = exact[hull[-2]]
                bx, by = exact[hull[-1]]
                if (bx - ax) * (y - ay) > (by - ay) * (x - ax):
                    break
                hull.pop()
            hull.append(i)
        return hull

    indices = range(len(ordered))
    # Each endpoint belongs to both chains.
    vertices = chain(indices)[:-1] + chain(reversed(indices))[:-1]
    return tuple(ordered[i] for i in vertices)


def half_perimeter(points: Points) -> float:
    """Half the hull perimeter, with a segment counted once and a point worth zero."""
    hull = convex_hull(points)
    if len(hull) <= 2:
        return dist(hull[0], hull[-1])
    return fsum(dist(hull[i - 1], p) / 2 for i, p in enumerate(hull))


def diameter(points: Points) -> float:
    """Largest Euclidean distance between two points, or zero for one point."""
    pairs = combinations(convex_hull(points), 2)
    return max((dist(a, b) for a, b in pairs), default=0.0)
