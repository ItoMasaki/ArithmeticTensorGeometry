"""Uniform four-site price bounds for diagonal demands and equal side capacities."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from typing import Literal

from ._joint_bounds import log_mass_bounds
from .gram import ExactFourSiteGram, four_site_gram_exact
from .product import _integer


@dataclass(frozen=True)
class DiagonalTargetResult:
    """Enclosure of the least margin per unit width over all positive-width placements.

    The upper endpoint is an outward bound at witness. If sharp, this
    placement attains the minimum and the interval only reflects rounding.
    Otherwise the lower endpoint uses the more conservative side average.
    """

    status: Literal["certified", "violated", "undecided"]
    margin_lower: Fraction
    margin_upper: Fraction
    sharp: bool
    witness: ExactFourSiteGram


def _slope_ok(n: int, d: int) -> bool:
    """Check 2 sqrt(n) (1 + 2^(-1-d/2)) <= d with integer arithmetic."""
    if d*d <= 4*n:
        return False
    # For d >= 20, 3 d² <= 2^(1+d/2) by induction. The correction
    # to 4n after squaring is then < 1, covered by the integer gap.
    if d >= 20:
        return True
    q = 1 << (1 + d//2)
    if d % 2 == 0:
        return 4*n*(q + 1)**2 <= (d*q)**2
    # With odd d the denominator is q sqrt(2). Isolate its radical
    # and check the sign before squaring.
    gap = 2*q*q*(d*d - 4*n) - 4*n
    return gap >= 0 and gap*gap >= 2*(8*n*q)**2


def _demand_rhombus(a: int, b: int) -> ExactFourSiteGram:
    # The rhombus has vertices (u,0), (0,v), (-u,0), (0,-v).
    # With no demand choose a nonzero representative to define the ratio.
    u, v = (a, b) if a or b else (1, 1)
    s = u*u + v*v
    return four_site_gram_exact((s, 4*u*u, s, s, 4*v*v, s), squared=True)


def diagonal_target_test(
    bits_02: int,
    bits_13: int,
    side_bits: int,
    selector_bits: int = 0,
    *,
    precision: int = 64,
) -> DiagonalTargetResult:
    """Test one menu over *all* Euclidean four-site configurations.

    Demand a and b bits on diagonals 02 and 13. Supply d bits on each
    of 01, 03, 12, 23, plus two zero-bit branches and k selector bits.
    Only the price inequality is checked. For d >= 8 under the slope
    condition of GeoRmsPrice.lean, the least normalized margin is

        k + log2(4 * 2**(d/2) + 2) - sqrt(a*a + b*b).

    A rhombus realizes this value. Outside the sharp regime the same
    witness supplies an upper bound. Replacing the root by a+b gives
    a universal lower bound. Rounding contributes at most 2**-precision
    to the interval span. Coincident configurations of width zero
    always satisfy the unnormalized inequality.
    """
    a = _integer(bits_02, "bits_02", 0)
    b = _integer(bits_13, "bits_13", 0)
    d = _integer(side_bits, "side_bits", 0)
    k = _integer(selector_bits, "selector_bits", 0)
    bits = _integer(precision, "precision", 0) + 1
    n = a*a + b*b
    sharp = not a or not b or (d >= 8 and _slope_ok(n, d))

    witness = _demand_rhombus(a, b)
    lo, hi = log_mass_bounds((Fraction(d, 2),)*4 + (0, 0), bits)
    unit = 1 << bits
    root = isqrt(n * unit**2)
    floor = Fraction(root, unit)
    ceil = Fraction(root + (root*root < n * unit**2), unit)
    lower = k + lo - (ceil if sharp else a + b)
    upper = k + hi - floor
    status = "certified" if lower >= 0 else "violated" if upper < 0 else "undecided"
    return DiagonalTargetResult(status, lower, upper, sharp, witness)
