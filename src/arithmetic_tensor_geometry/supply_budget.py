"""Exact peak budgets for finite families of supply branches."""

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from numbers import Integral, Rational

from .product import _integer


def _rational(value, name: str) -> Fraction:
    if isinstance(value, Integral):
        # Convert fixed-width integers before products or floor divisions.
        return Fraction(_integer(value, name, 0))
    if isinstance(value, Rational) and value >= 0:
        return Fraction(value)
    raise ValueError(f"{name} must be a nonnegative exact rational")


def _widths(widths) -> tuple[Fraction, ...]:
    try:
        w = tuple(_rational(v, "width") for v in widths)
    except TypeError as exc:
        raise ValueError("expected an iterable of widths") from exc
    if not w:
        raise ValueError("at least one width is required")
    return w


def _caps(w, budget, zero_cap):
    return tuple(budget // width if width else zero_cap for width in w)


def budget_capacities(
    widths: Iterable[int | Fraction], budget: int | Fraction, *, zero_cap: int = 0
) -> tuple[int, ...]:
    """Largest integer capacities with branch costs at most budget.

    Widths and budget must be nonnegative exact rationals. A branch of
    width zero has no bound from the budget alone. Each such branch uses
    the separate nonnegative integer zero_cap. Keep the selector separate.
    """
    return _caps(_widths(widths), _rational(budget, "budget"), _integer(zero_cap, "zero_cap", 0))


@dataclass(frozen=True)
class SupplyBudget:
    """A normalized capacity vector and the first original peak index."""

    widths: tuple[Fraction, ...]
    peak: Fraction
    capacities: tuple[int, ...]
    zero_cap: int
    witness: int

    @property
    def next_peak(self) -> Fraction | None:
        """First larger budget at which any positive-width capacity increases."""
        return min((w*(c+1) for w, c in zip(self.widths, self.capacities) if w), default=None)


def normalize_supply(
    widths: Iterable[int | Fraction], capacities: Iterable[int]
) -> SupplyBudget:
    """Enlarge capacities at the same maximum weighted branch cost.

    For positive width w, the normalized capacity is floor(peak / w).
    Zero-width branches share the largest original capacity among those
    branches, or zero if none exist. The maximum weighted cost stays fixed
    while the log-sum price can increase. This computes only the scalar
    normalization and makes no assertion of modular reachability.
    """
    w = _widths(widths)
    try:
        x = tuple(_integer(c, "capacity", 0) for c in capacities)
    except TypeError as exc:
        raise ValueError("expected an iterable of capacities") from exc
    if len(x) != len(w):
        raise ValueError("expected one capacity per width")

    witness = max(range(len(w)), key=lambda i: w[i]*x[i])
    peak = w[witness]*x[witness]
    zero_cap = max((c for width, c in zip(w, x) if not width), default=0)
    return SupplyBudget(w, peak, _caps(w, peak, zero_cap), zero_cap, witness)


def minimal_excess_demands(
    widths: Iterable[int | Fraction], threshold: int | Fraction
) -> Iterator[tuple[int, ...]]:
    """Enumerate demands just over a nonnegative exact threshold.

    A tuple qualifies if removing any one of its requested bits brings its
    weighted cost back to or below the threshold. All widths must be positive.
    The iterator preserves the input coordinate order and does not test
    whether the modular comparison holds.
    """
    w = _widths(widths)
    if not all(w):
        raise ValueError("demand widths must be positive")
    q = _rational(threshold, "threshold")
    order = sorted(range(len(w)), key=w.__getitem__, reverse=True)

    def generate():
        t = [0] * len(w)
        stack = [(0, q)]
        while stack:
            depth, remaining = stack[-1]
            i = order[depth]
            if t[i] == 0:
                # First visit. The least overflow at i is minimal because
                # all earlier widths are at least w[i]. Later entries are zero.
                t[i] = remaining // w[i] + 1
                yield tuple(t)
            if depth + 1 == len(w):
                t[i] = 0
                stack.pop()
                continue
            # Explore each prefix that fits, keeping only unfinished frames.
            t[i] -= 1
            if t[i] == 0:
                stack.pop()
            stack.append((depth + 1, remaining - t[i] * w[i]))

    return generate()
