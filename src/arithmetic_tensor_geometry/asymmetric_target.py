"""Uniform optimization for four independent side capacities and two demands."""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Literal

from ._asymmetric_boxes import refine_boxes, root_bounds
from ._asymmetric_line import line_candidate
from ._asymmetric_search import planar_candidate
from ._joint_bounds import _log_units, _power_units, log_mass_bounds
from .diagonal_target import _demand_rhombus, _slope_ok
from .euclidean import euclidean_cut_test
from .gram import ExactFourSiteGram, four_site_gram_exact
from .gram_target import gram_target_test
from .joint import _normalize, _payoffs, _row_bounds
from .product import _integer

_SIDES = ((0, 1), (0, 3), (1, 2), (2, 3))
_DIAGONALS = ((0, 2), (1, 3))


@dataclass(frozen=True)
class AsymmetricTargetResult:
    """Rational enclosure of the least price margin per unit of full width.

    The feasible witness certifies the upper endpoint. If sharp, that
    witness attains the global minimum and only rounding separates the
    endpoints. Otherwise their difference includes the optimization gap.
    """

    status: Literal["certified", "violated", "undecided"]
    margin_lower: Fraction
    margin_upper: Fraction
    sharp: bool
    witness: ExactFourSiteGram
    splits: int


def _line(points):
    return four_site_gram_exact(tuple((x-y)**2 for x, y in combinations(points, 2)), squared=True)


def _cheap(c: int, limit: int) -> bool:
    # Compare c*2**c to limit with no enormous left shift.
    return c == 0 or (c < limit.bit_length() and c << c <= limit)


def _weighted_lower(d, a, b, bits):
    """GeoAsymEstimate.asym_rms_lower, for all four capacities >= 8."""
    s = sum(Fraction(1, c*c) for c in d)
    mass = min(d)**2 * s  # At least one, since a minimum is attained.
    height = _log_units(mass.numerator, mass.denominator, bits)[0]
    t = root_bounds(1/s, bits)[0]
    norm = root_bounds(Fraction(a*a+b*b), bits)[1]
    # Interpolate the Euler and unit-diameter bounds until the residual
    # slope becomes nonnegative. norm rounds up and t rounds down.
    r = Fraction(1) if t >= norm else t/norm
    return Fraction(height, 1 << bits) + t - r*norm - (1-r)*(a+b)


def asymmetric_target_test(
    bits_02: int,
    bits_13: int,
    side_bits: Iterable[int],
    selector_bits: int = 0,
    *,
    precision: int = 64,
    max_splits: int = 32,
) -> AsymmetricTargetResult:
    """Optimize one price inequality over all Euclidean four-site shapes.

    Side capacities are in order 01,03,12,23. Two zero-bit diagonal
    branches are included. All inputs are nonnegative integers. A zero
    full width automatically satisfies the unnormalized price inequality.

    precision sets the rounding target in bits. max_splits limits the
    number of bisections after analytic estimates and candidate search.
    Zero skips the adaptive cover. A fixed budget need not close the gap.
    Only outward rational bounds determine the status. A negative upper
    endpoint concerns this menu and does not establish a modular comparison.
    """
    a = _integer(bits_02, "bits_02", 0)
    b = _integer(bits_13, "bits_13", 0)
    k = _integer(selector_bits, "selector_bits", 0)
    bits = _integer(precision, "precision", 0) + 3
    budget = _integer(max_splits, "max_splits", 0)
    try:
        d = tuple(_integer(c, "side_bits", 0) for c in side_bits)
    except TypeError as exc:
        raise ValueError("side_bits must contain four capacities") from exc
    if len(d) != 4:
        raise ValueError("side_bits must contain four capacities in order 01,03,12,23")

    def result(lo, hi, witness, sharp=False, splits=0):
        if witness is None:
            witness = _demand_rhombus(a, b)
        lo, hi = lo + k, hi + k
        status = "certified" if lo >= 0 else "violated" if hi < 0 else "undecided"
        return AsymmetricTargetResult(status, lo, hi, sharp or lo == hi, witness, splits)

    # A balanced cut can simultaneously minimize supply and saturate
    # both demands. Try the two possible pairs of paid opposite sides.
    cuts = ((0, 3, 1, 2, (0, 1, 1, 0)), (1, 2, 0, 3, (0, 0, 1, 1)))
    for i, j, u, v, points in cuts:
        threshold = min(d[u], d[v])
        if _cheap(d[i], threshold) and _cheap(d[j], threshold):
            lo, hi = log_mass_bounds((d[i], d[j], 0, 0, 0, 0), bits)
            return result(lo-a-b, hi-a-b, _line(points), True)

    # Monotonicity preserves the uniform lower bound. Price its rhombus
    # with the actual capacities, postponing symbolic Gram factorization
    # until it wins. This also avoids factoring huge a²+b² unnecessarily.
    n = a*a + b*b
    c = min(d)
    root_lo, root_hi = root_bounds(Fraction(n), bits)
    sharp = not a or not b or (c >= 8 and _slope_ok(n, c))
    lo, _ = log_mass_bounds((Fraction(c, 2),)*4 + (0, 0), bits)
    _, hi = log_mass_bounds(tuple(Fraction(v, 2) for v in d) + (0, 0), bits)
    lower = lo - (root_hi if sharp else a+b)
    upper, witness = hi-root_lo, None
    if c == max(d) and sharp:
        return result(lower, upper, witness, True)
    if c >= 8:
        lower = max(lower, _weighted_lower(d, a, b, bits))

    # Split both paths between the endpoints of either diagonal.
    # Interchanging 0 with 1 and 2 with 3 exchanges 03 and 12.
    places = bits + max(d).bit_length() + 6
    for swap in (False, True):
        capacities = (d[0], d[2], d[1], d[3]) if swap else d
        active, other = (b, a) if swap else (a, b)
        x, y, exact = line_candidate(capacities, active, places)
        scores = tuple(c*t for c, t in zip(capacities, (x, y, 1-x, 1-y)))
        lo, hi = log_mass_bounds((*scores, 0, 0), bits)
        cost = active + other*abs(x-y)
        points = (x, 0, y, 1) if swap else (0, x, 1, y)
        if not other and exact:
            return result(lo-cost, hi-cost, _line(points), True)
        # Even an irrational optimal split can be approximated. Use its
        # rationalized Gibbs distribution on every cut, independently
        # of whether the candidate satisfies the exact slope test.
        if not other:
            values = (*scores, 0, 0)
            peak = max(values)
            p = _normalize(_power_units(peak-s, places)[0] for s in values)
            rows = _payoffs([((0, 2), active)], zip(_SIDES + _DIAGONALS, (*capacities, 0, 0)), 0)
            lower = max(lower, min(_row_bounds(rows, p, bits)))
        if hi-cost < upper:
            upper, witness = hi-cost, _line(points)

    if upper-lower <= Fraction(1, 1 << (bits-3)):
        return result(lower, upper, witness)

    # Include the two balanced cuts even when the slope test fails.
    for i, j, _, _, points in cuts:
        _, hi = log_mass_bounds((d[i], d[j], 0, 0, 0, 0), bits)
        if hi-a-b < upper:
            upper, witness = hi-a-b, _line(points)

    demands = tuple(zip(_DIAGONALS, (a, b)))
    supplies = tuple(zip(_SIDES + _DIAGONALS, (*d, 0, 0)))
    region = euclidean_cut_test(demands, supplies, precision=bits, max_steps=64)
    lower = max(lower, region.margin_lower)
    squares = planar_candidate(d, a, b)
    if squares is not None:
        candidate = four_site_gram_exact(squares, squared=True)
        hi = gram_target_test(candidate, demands, supplies, precision=bits).margin_upper
        if hi < upper:
            upper, witness = hi, candidate

    splits = 0
    if budget and upper-lower > Fraction(1, 1 << (bits-3)):
        lower, upper, squares, splits = refine_boxes(d, a, b, bits, budget, lower, upper)
        if squares is not None:
            witness = four_site_gram_exact(squares, squared=True)
    return result(lower, upper, witness, splits=splits)
