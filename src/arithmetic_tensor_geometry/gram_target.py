"""A Gaussian price certificate at one four-site Euclidean placement."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import isqrt
from typing import Literal

from ._gram_bounds import _sqrt
from ._joint_bounds import log_mass_bounds
from .gram import ExactFourSiteGram, four_site_gram_exact
from .joint import _Matrix, _Menu, _payoffs
from .product import _FOUR_CUTS, _integer


@dataclass(frozen=True)
class GramTargetResult:
    """Outward bounds on supply minus demand per unit of Gaussian width."""

    status: Literal["certified", "violated", "undecided"]
    margin_lower: Fraction
    margin_upper: Fraction


def _length_classes(squares):
    """Write proportional lengths as rational multiples of one square root."""
    classes = {}
    roots = []
    for x in sorted(set(squares) - {0}, reverse=True):
        for r in roots:
            ratio = x / r
            product = int(ratio.p) * int(ratio.q)
            n = isqrt(product)
            if n * n == product:
                classes[x] = r, Fraction(n, int(ratio.q))
                break
        else:
            roots.append(x)
            classes[x] = x, Fraction(1)
    return classes


def _price_forms(profile: ExactFourSiteGram, rows: _Matrix):
    """Each exponent is a constant plus a linear combination of d_ij/(2W)."""
    squares = profile.squared_distances
    classes = _length_classes(squares)

    def collect(terms):
        coefficients = Counter()
        for x, coefficient in terms:
            if x and coefficient:
                root, scale = classes[x]
                coefficients[root] += coefficient * scale
        return coefficients

    # In a plane, 2W is the hull perimeter. Eliminate one radical to
    # preserve equalities even with repeated or collinear sites.
    if profile.planar:
        hull = collect((x, 1) for x in profile._hull_squares())
        pivot = max(hull, key=hull.get)

    for col in zip(*rows):
        # Invert the seven cut masses before any rounding. A singleton
        # contributes W minus a triangle half-perimeter, a balanced cut
        # contributes a crossing half-perimeter minus W.
        constant = Fraction(sum(col[:4]) - sum(col[4:]))
        terms = collect(
            (squares[i, j],
             sum(c for c, side in zip(col[4:], _FOUR_CUTS[4:]) if (i in side) != (j in side))
             - sum(col[k] for k in range(4) if k != i and k != j))
            for i, j in combinations(range(4), 2)
        )
        if profile.planar:
            shift = terms[pivot] / hull[pivot]
            constant += shift
            for x, coefficient in hull.items():
                terms[x] -= shift * coefficient
        yield constant, {x: c for x, c in terms.items() if c}


def _score_bounds(profile, forms, precision):
    # For diameter one, W >= 1 and d <= 1. If both input spans are eps,
    # each enclosure of d/(2W) has span at most eps.
    size = max(sum(map(abs, terms.values())) for _, terms in forms)
    if not size:
        for constant, _ in forms:
            yield constant, constant
        return
    bits = precision + 1 + int(size).bit_length()
    unit = 1 << bits
    low, high = map(Fraction, profile.gaussian_width_bounds(bits))
    low = max(Fraction(1), low)
    squares = {x for _, terms in forms for x in terms}
    roots = {x: _sqrt(x, unit) for x in squares}
    for constant, terms in forms:
        # All signed lengths share the same denominator. Divide only once.
        lo = hi = Fraction(0)
        for x, c in terms.items():
            left, right = roots[x]
            lo += c * (left if c > 0 else right)
            hi += c * (right if c > 0 else left)
        yield (constant + lo / (2 * unit * (high if lo > 0 else low)),
               constant + hi / (2 * unit * (low if hi > 0 else high)))


def gram_target_test(
    profile: ExactFourSiteGram,
    demands: _Menu,
    supplies: _Menu,
    selector_bits: int = 0,
    *,
    precision: int = 64,
) -> GramTargetResult:
    """Test the fixed-menu price inequality at one realizable Gram profile.

    Menus follow joint_cut_test. The six squared distances must be rational.
    For cut input, supplied_width is ignored. Gaussian widths are reconstructed
    from the distances. The margin is zero if all four sites coincide.
    Otherwise its enclosure has span at most 2**-precision. A violation
    concerns this price inequality only and gives no modular counterexample.
    """
    k = _integer(selector_bits, "selector_bits", 0)
    precision = _integer(precision, "precision", 0)
    rows = _payoffs(demands, supplies, k)
    if not isinstance(profile, ExactFourSiteGram) or not profile.realizable:
        raise ValueError("expected a realizable four-site Gram profile")
    squares = profile.squared_distances
    if not all(x.is_Rational for x in squares):
        raise ValueError("bounds require rational squared distances")
    diameter2 = max(squares)
    if not diameter2:
        return GramTargetResult("certified", Fraction(0), Fraction(0))

    # Scaling all lengths by the reciprocal diameter preserves every price
    # ratio, including when the diameter is far outside floating-point range.
    profile = four_site_gram_exact(squares / diameter2, squared=True)
    if not profile.realizable:
        raise ValueError("the six squared distances must be realizable")
    forms = tuple(_price_forms(profile, rows))
    left, right = zip(*_score_bounds(profile, forms, precision))
    # Log-sum-exp is increasing and 1-Lipschitz in the maximum norm.
    # Reserve half the error for scores and a quarter for each endpoint.
    lo, _ = log_mass_bounds(left, precision + 2)
    _, hi = log_mass_bounds(right, precision + 2)
    status = "certified" if lo >= 0 else "violated" if hi < 0 else "undecided"
    return GramTargetResult(status, lo, hi)
