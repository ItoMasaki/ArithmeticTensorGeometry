"""Exact scalar witnesses for the asymptotic supply comparison."""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction

from ._joint_bounds import _log_units
from .product import _integer
from .supply_budget import _rational, normalize_supply


def _above_log2(gap: Fraction, m: int) -> bool:
    """Decide 2**p > m**q for gap = p/q and m >= 1."""
    p, q = gap.numerator, gap.denominator
    floor = m.bit_length() - 1
    if p <= floor * q:
        return False
    if p >= (floor + 1) * q or m == 1 << floor:
        return True
    if m.bit_length() * q <= 4096:
        return (m**q).bit_length() <= p

    # A non-power of two has irrational log2 by prime factorization.
    # Refinement therefore terminates. Only the precision needed to
    # separate p/q from log2(m) determines the mantissa size.
    precision = 32
    while True:
        lower, error = _log_units(m, 1, precision)
        scaled = p << precision
        if scaled <= lower * q:
            return False
        if scaled > (lower + error) * q:
            return True
        precision *= 2


@dataclass(frozen=True)
class RateObstruction:
    """A strict price violation conditional on a modular comparison.

    Each comparison tuple (p, m, q) represents 2**p > m**q. The
    exponents are recorded without materializing the powers. Both the
    original and reduced demand use the same peak and selector charge.
    """

    widths: tuple[Fraction, ...]
    capacities: tuple[int, ...]
    normalized_capacities: tuple[int, ...]
    peak: Fraction
    demand: tuple[int, ...]
    minimal_demand: tuple[int, ...]
    demand_cost: Fraction
    minimal_cost: Fraction
    selector_bits: int
    total_width: Fraction

    def _comparison(self, cost: Fraction) -> tuple[int, int, int]:
        gap = (cost - self.peak) / self.total_width - self.selector_bits
        return gap.numerator, len(self.widths), gap.denominator

    @property
    def comparison(self) -> tuple[int, int, int]:
        return self._comparison(self.demand_cost)

    @property
    def minimal_comparison(self) -> tuple[int, int, int]:
        return self._comparison(self.minimal_cost)


def rate_obstruction(
    widths: Iterable[int | Fraction],
    capacities: Iterable[int],
    demand: Iterable[int],
    selector_bits: int,
    total_width: int | Fraction,
) -> RateObstruction | None:
    """Check T > B + total_width * (selector_bits + log2(branch_count)).

    Widths must be positive exact rationals. T is the weighted demand,
    and B is the maximum weighted branch capacity. Count every branch,
    including zero-capacity branches. Return None if this particular
    inequality is not strict, which says nothing about other inputs.

    A witness rules out PeakRateTest only if the corresponding modular
    comparison holds. This function does not decide that relation.
    Normalization and reducing the demand preserve any given relation.
    """
    try:
        x = tuple(_integer(c, "capacity", 0) for c in capacities)
        t = tuple(_integer(c, "demand", 0) for c in demand)
    except TypeError as exc:
        raise ValueError("expected iterables of capacities and demands") from exc
    budget = normalize_supply(widths, x)
    w = budget.widths
    k = _integer(selector_bits, "selector_bits", 0)
    delta = _rational(total_width, "total_width")
    if not all(w) or not delta:
        raise ValueError("branch widths and total_width must be positive")
    if len(t) != len(w):
        raise ValueError("expected one demand per width")

    def exceeds(cost):
        return _above_log2((cost - budget.peak) / delta - k, len(w))

    total = sum(v * n for v, n in zip(w, t))
    if not exceeds(total):
        return None

    # Minimize each entry with the others fixed. Subsequent reductions
    # can only decrease cost, so a previously necessary bit stays necessary.
    reduced = list(t)
    cost = total
    for i, (v, n) in enumerate(zip(w, t)):
        if not n:
            continue
        rest = cost - v * n
        if exceeds(rest):
            reduced[i], cost = 0, rest
            continue
        lo, hi = 0, n
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if exceeds(rest + v * mid):
                hi = mid
            else:
                lo = mid
        reduced[i], cost = hi, rest + v * hi

    return RateObstruction(w, x, budget.capacities, budget.peak, t, tuple(reduced),
                           total, cost, k, delta)
