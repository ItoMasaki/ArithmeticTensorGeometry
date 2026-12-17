"""Adaptive interval cover of the triangular frames from GeoAsymTarget."""

from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, count
from math import isqrt

from ._asymmetric_frame import frame_bounds
from ._joint_bounds import log_mass_bounds

_PAIRS = tuple(combinations(range(4), 2))
_SIDES = (0, 2, 3, 5)
_TRIANGLES = ((0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5))
_CYCLES = (_SIDES, (0, 1, 4, 5), (1, 2, 3, 4))


def root_bounds(q: Fraction, bits: int) -> tuple[Fraction, Fraction]:
    """Enclose a nonnegative square root on a dyadic mesh."""
    n, d = q.numerator << (2*bits), q.denominator
    r = isqrt(n // d)
    return Fraction(r, 1 << bits), Fraction(r + (d*r*r != n), 1 << bits)


def _corners(x):
    return ((0, 0, 0), (x[0], 0, 0), (x[1], x[2], 0), (x[3], x[4], x[5]))


def _distances(left, right, bits):
    """Bound each edge using its three coordinate difference intervals."""
    start, end = _corners(left), _corners(right)
    for i, j in _PAIRS:
        least = most = 0
        for l, r, u, v in zip(start[i], end[i], start[j], end[j]):
            least += max(0, l-v, u-r)**2
            most += max(v-l, r-u)**2
        yield root_bounds(least, bits)[0], root_bounds(most, bits)[1]


def _cell(d, a, b, left, right, bits):
    """Lower bound on the entire box, upper bound at its feasible center."""
    center = tuple((u+v)/2 for u, v in zip(left, right))
    radius = max(v-u for u, v in zip(left, right))/2
    scale = max(d) + a + b
    places = bits + scale.bit_length() + 4
    squares, w0, w1 = frame_bounds(center, places)
    w0 = max(Fraction(1), w0)
    lo, hi = zip(*(root_bounds(s, places) for s in squares))

    def price(sides, diagonals, supply_width, demand_width, endpoint):
        scores = tuple(c*sides[i]/supply_width for c, i in zip(d, _SIDES))
        cost = (a*diagonals[1] + b*diagonals[4])/demand_width
        return log_mass_bounds((*scores, 0, 0), bits)[endpoint] - cost

    upper = price(hi, lo, w0, w1, 1)
    lower = price(lo, hi, w1, w0, 0) - 10*scale*radius

    # Tighten the Lipschitz estimate using per-edge boxes. Each full
    # width dominates every triangle half-perimeter and is bounded by
    # every tour half-length (GeoGramInterval). A unit coordinate remains
    # fixed throughout. The three moving sites contribute at most 6r.
    low, high = zip(*_distances(left, right, places))
    wl = max(Fraction(1), w0 - 6*radius, *(sum(low[i] for i in t)/2 for t in _TRIANGLES))
    wh = min(w1 + 6*radius, *(sum(high[i] for i in t)/2 for t in _CYCLES))
    capped = tuple(min(wl, h) for h in high)
    lower = max(lower, price(low, capped, wh, wl, 0))
    return lower, upper, squares


def refine_boxes(d, a, b, bits, budget, lower, upper):
    """Bisect a longest coordinate of the least certified box first."""
    queue = []
    serial = count()
    best = None

    def push(left, right, floor):
        nonlocal upper, best
        lo, hi, squares = _cell(d, a, b, left, right, bits)
        if hi < upper:
            upper, best = hi, squares
        # Retain the parent certificate even when re-rounding its children.
        heappush(queue, (max(floor, lo), next(serial), left, right))

    # Every valid frame or its central reflection has a +1 coordinate.
    one = Fraction(1)
    for face in range(6):
        push(tuple(one if j == face else -one for j in range(6)), (one,)*6, lower)
    splits = 0
    while splits < budget and upper - queue[0][0] > Fraction(1, 1 << (bits-3)):
        floor, _, left, right = heappop(queue)
        axis = max(range(6), key=lambda i: right[i]-left[i])
        mid = ((left[axis]+right[axis])/2,)
        push(left, right[:axis]+mid+right[axis+1:], floor)
        push(left[:axis]+mid+left[axis+1:], right, floor)
        splits += 1
    return queue[0][0], upper, best, splits
