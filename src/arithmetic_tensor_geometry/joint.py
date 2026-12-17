"""Simultaneous four-site cut prices for a fixed demand and supply menu."""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement
from math import fsum, log2
from typing import Literal

from ._joint_bounds import entropy_bounds, log_mass_bounds
from .product import _FOUR_CUTS, _integer
from .quad import _sites

_Menu = Iterable[tuple[Iterable[int], int]]
_Weights = tuple[Fraction, ...]
_Matrix = tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class JointCutResult:
    """Bounds on the worst supply minus demand price per unit of total width.

    Both witnesses can be replayed as inputs to joint_cut_test. Probabilities
    follow the input supply order. Cut weights and row lower bounds follow
    the sides {0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3} in that order.
    """

    status: Literal["certified", "violated", "undecided"]
    margin_lower: Fraction
    margin_upper: Fraction
    row_lower: _Weights
    probabilities: _Weights
    cut_weights: _Weights
    iterations: int


def _simplex(values, n, name):
    weights = tuple(values)
    if any(isinstance(v, bool) or not isinstance(v, (int, Fraction)) for v in weights):
        raise ValueError(f"{name} requires integer or Fraction entries")
    if len(weights) != n or min(weights) < 0 or sum(weights) != 1:
        raise ValueError(f"{name} requires {n} nonnegative entries summing to one")
    return tuple(map(Fraction, weights))


def _payoffs(demands: _Menu, supplies: _Menu, k: int) -> _Matrix:
    def columns(menu):
        for sites, bits in menu:
            sites = _sites(sites)
            bits = _integer(bits, "bits", 0)
            yield tuple(bits if sites & side and sites - side else 0 for side in _FOUR_CUTS)

    costs = [0] * len(_FOUR_CUTS)
    for col in columns(demands):
        for j, value in enumerate(col):
            costs[j] += value
    supply = tuple(columns(supplies))
    if not supply:
        raise ValueError("at least one supply branch is required")
    return tuple(tuple(k - demand + col[j] for col in supply)
                 for j, demand in enumerate(costs))


def _normalize(values) -> _Weights:
    weights = tuple(map(Fraction, values))
    total = sum(weights)
    return tuple(v / total for v in weights)


def _powers(scores):
    peak = max(scores)
    return [2.0 ** float(max(-1100, v - peak)) for v in scores]


def _search(rows: tuple[tuple[int | float, ...], ...], steps: int) -> tuple[_Weights, int]:
    """Exchange mass between two cuts at a time to minimize log-sum-exp."""
    n = len(rows)
    # The search is optional. Even values outside the float range can
    # be checked with exact witnesses or the uniform starting point.
    if steps == 0 or any(abs(x) >= 1 << 900 for row in rows for x in row):
        return (Fraction(1, n),) * n, 0

    # Start on a vertex or the midpoint of an edge when it is better
    # than the uniform mixture. This avoids slow alternating steps on
    # narrow valleys formed by two competing cuts.
    columns = tuple(zip(*rows))

    def value(scores):
        return max(scores) + log2(fsum(_powers(scores)))

    q = [1.0 / n] * n
    best = value([sum(col) / n for col in columns])
    for j, k in combinations_with_replacement(range(n), 2):
        score = value([(a + b) / 2 for a, b in zip(rows[j], rows[k])])
        if score < best:
            q = [0.0] * n
            q[j] = 0.5
            q[k] += 0.5
            best = score

    iterations = 0
    while iterations < steps:
        scores = [fsum(u * x for u, x in zip(q, col)) for col in columns]
        mass = _powers(scores)
        # Common positive normalization of the gradient can be omitted.
        grad = [fsum(m * x for m, x in zip(mass, row)) for row in rows]
        donor = max((j for j in range(n) if q[j] > 0), key=grad.__getitem__)
        dest = min(range(n), key=grad.__getitem__)
        if grad[donor] - grad[dest] <= 1e-11 * fsum(mass):
            break
        delta = [a - b for a, b in zip(rows[dest], rows[donor])]

        def slope(step):
            powers = _powers([s + step * d for s, d in zip(scores, delta)])
            return fsum(m * d for m, d in zip(powers, delta))

        lo, hi = 0.0, q[donor]
        if slope(hi) > 0:
            # Along this line the derivative of the exponential sum
            # is monotone. Its sign is unchanged by the peak shift.
            for _ in range(54):
                mid = (lo + hi) / 2
                if slope(mid) < 0:
                    lo = mid
                else:
                    hi = mid
        q[donor] -= hi
        q[dest] += hi
        iterations += 1
    return _normalize(q), iterations


def _row_bounds(rows: _Matrix, p: _Weights, precision: int) -> _Weights:
    entropy, _ = entropy_bounds(p, precision)
    return tuple(entropy + sum(v * a for v, a in zip(p, row)) for row in rows)


def joint_cut_test(
    demands: _Menu,
    supplies: _Menu,
    selector_bits: int = 0,
    *,
    probabilities: Iterable[int | Fraction] | None = None,
    cut_weights: Iterable[int | Fraction] | None = None,
    max_steps: int = 256,
    precision: int = 64,
) -> JointCutResult:
    """Test a fixed price inequality over all nonnegative four-site cut weights.

    Each entry is (sites, bits) with distinct sites in 0..3 and integer
    bits >= 0. Supply branches are counted with multiplicity. Optional
    exact distributions fix either witness. Otherwise search for a cut
    distribution and use its Gibbs probabilities as a branch candidate.

    Only outward rational bounds determine the status. Precision controls
    rounding error in each endpoint (at most 2**-precision), independently
    of the optimization gap. A negative upper bound witnesses a violation
    for a cut measure, which need not be Euclidean. This test does not
    check whether the modular comparison exists.
    """
    k = _integer(selector_bits, "selector_bits", 0)
    steps = _integer(max_steps, "max_steps", 0)
    precision = _integer(precision, "precision", 0)
    rows = _payoffs(demands, supplies, k)
    if probabilities is not None:
        p = _simplex(probabilities, len(rows[0]), "probabilities")
    if cut_weights is None:
        q, iterations = _search(rows, steps)
    else:
        q = _simplex(cut_weights, len(rows), "cut_weights")
        iterations = 0

    scores = [sum(u * a for u, a in zip(q, col)) for col in zip(*rows)]
    if probabilities is None:
        p = _normalize(_powers(scores))
    row_lower = _row_bounds(rows, p, precision)
    lower = min(row_lower)
    _, upper = log_mass_bounds(scores, precision)
    status = "certified" if lower >= 0 else "violated" if upper < 0 else "undecided"
    return JointCutResult(status, lower, upper, row_lower, p, q, iterations)
