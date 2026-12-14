"""Certified intervals for the planar spectral value of an unstructured tensor."""

from dataclasses import dataclass
from itertools import chain

import sympy as sp

from ._basis import lift, transformed
from ._lower import lower_candidates
from ._upper import upper_candidates
from .certificates import DiagonalWitness, _array
from .exact import exact_points, sign
from .product import _integer


def _placement(points, ndim):
    points = exact_points(points)
    if len(points) != ndim:
        raise ValueError("expected one planar point per tensor axis")
    if any(x.free_symbols for point in points for x in point):
        raise ValueError("search requires fixed coordinates")
    return points


def _same(a, b):
    # Equality must follow from a symbolic identity, never from a tolerance.
    return a == b or sp.expand_mul(a - b) == 0


@dataclass(frozen=True)
class SpectralBounds:
    """Best verified endpoints and their replayable local maps."""

    lower: sp.Expr
    upper: sp.Expr
    lower_witness: DiagonalWitness | None
    upper_witness: DiagonalWitness | None
    lower_checked: int
    upper_checked: int

    @property
    def is_exact(self) -> bool:
        return _same(self.lower, self.upper)

    @property
    def gap(self) -> sp.Expr:
        return sp.S.Zero if self.is_exact else self.upper - self.lower

    def verify(self, tensor, points, *, max_entries=100_000) -> bool:
        """Recompute both coefficient identities and prices, without running search."""
        array = _array(tensor, max_entries)
        sites = _placement(points, array.ndim)
        lo, hi = self.lower_witness, self.upper_witness
        if not array.any():
            return lo is None and hi is None and self.lower == self.upper == -sp.oo
        return (
            lo is not None and hi is not None
            and lo._lower(array) and hi._upper(array)
            and _same(self.lower, lo.price(sites)) and _same(self.upper, hi.price(sites))
        )


def _best(array, sites, candidates, *, lower, initial=(None, None, 0)):
    best, winner, count = initial
    for witness in candidates:
        if not isinstance(witness, DiagonalWitness):
            raise TypeError("expected a DiagonalWitness")
        valid = witness._lower(array) if lower else witness._upper(array)
        if not valid:
            direction = "lower" if lower else "upper"
            raise ValueError(f"invalid {direction} witness ({witness.method})")
        price = witness.price(sites)
        count += 1
        if best is None or sign(price - best if lower else best - price) > 0:
            winner, best = witness, price
    return best, winner, count


def search_bounds(
    tensor, points, *, budget=128, basis_changes=True, lower_witnesses=(), upper_witnesses=(),
    max_entries=100_000,
) -> SpectralBounds:
    """Find an interval for P₂(T) using exact local restrictions.

    Entries are real or complex rationals. Finite floats are interpreted
    as their stored binary values. A mandatory seed is followed by at most
    budget optional trials per side and per basis. Supplied witnesses are always
    checked, independently of the budget. Counts refer to checked maps,
    not failed search attempts. No claim of global optimality is made.
    """
    budget = _integer(budget, "budget", 0)
    array = _array(tensor, max_entries)
    sites = _placement(points, array.ndim)
    if not array.any():
        if tuple(lower_witnesses) or tuple(upper_witnesses):
            raise ValueError("the zero tensor uses no diagonal witnesses")
        return SpectralBounds(-sp.oo, -sp.oo, None, None, 0, 0)
    low = _best(
        array, sites, chain(lower_candidates(array, budget), lower_witnesses), lower=True
    )
    high = _best(
        array, sites, chain(upper_candidates(array, budget), upper_witnesses), lower=False
    )
    if basis_changes and budget and not _same(low[0], high[0]):
        for method, frames, core in transformed(array):
            lower = (lift(w, method, frames, lower=True) for w in lower_candidates(core, budget))
            upper = (lift(w, method, frames, lower=False) for w in upper_candidates(core, budget))
            low = _best(array, sites, lower, lower=True, initial=low)
            high = _best(array, sites, upper, lower=False, initial=high)
            if _same(low[0], high[0]):
                break
    return SpectralBounds(low[0], high[0], low[1], high[1], low[2], high[2])
