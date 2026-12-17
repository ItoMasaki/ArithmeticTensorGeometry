"""Simultaneous price certificates for all four-site Hilbert placements."""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal

from ._region import region_vertices
from ._region_search import region_candidate
from .joint import _Menu, _Weights, _normalize, _payoffs, _powers, _row_bounds, _search, _simplex
from .product import _integer


@dataclass(frozen=True)
class EuclideanCutCell:
    """One branch distribution and its guaranteed surplus per unit width.

    Rotate the three balanced cuts (01, 02, 03) to the left by order
    positions to obtain a, b, c. Here c is lightest and the interval
    bounds (b-c)/(a+b-2c). Ties a=b=c belong to every interval.
    """

    order: int
    left: Fraction
    right: Fraction
    probabilities: _Weights
    margin_lower: Fraction


@dataclass(frozen=True)
class EuclideanCutResult:
    """A lower bound valid on the union of all the indicated regions."""

    status: Literal["certified", "undecided"]
    margin_lower: Fraction
    cells: tuple[EuclideanCutCell, ...]


def _margin(bounds: _Weights, vertices: tuple[_Weights, ...]) -> Fraction:
    return min(sum(w * r for w, r in zip(v, bounds)) for v in vertices)


def euclidean_cut_test(
    demands: _Menu,
    supplies: _Menu,
    selector_bits: int = 0,
    *,
    subdivisions: int = 2,
    precision: int = 64,
    max_steps: int = 256,
    probabilities: Iterable[Iterable[int | Fraction]] | None = None,
) -> EuclideanCutResult:
    """Certify a fixed price comparison for all real inner product placements.

    Menus follow joint_cut_test. With n subdivisions there are 3*n cells,
    ordered first by the cyclic cut order, then by increasing interval.
    Pass one exact branch distribution per cell to skip numerical search.
    Search also considers the original unrestricted witness in each cell.

    Heights and entropy are rounded down using integer arithmetic with
    at most 2**-precision error in each. Only rational lower bounds decide
    the result. The tested regions include non-Euclidean weights, so an
    inconclusive certificate does not establish a counterexample. This
    function does not check the underlying modular comparison.
    """
    k = _integer(selector_bits, "selector_bits", 0)
    n = _integer(subdivisions, "subdivisions")
    precision = _integer(precision, "precision", 0)
    steps = _integer(max_steps, "max_steps", 0)
    rows = _payoffs(demands, supplies, k)

    if probabilities is None:
        q, _ = _search(rows, steps)
        common = _normalize(_powers([sum(w * a for w, a in zip(q, col)) for col in zip(*rows)]))
        common_bounds = _row_bounds(rows, common, precision)
    else:
        witnesses = tuple(_simplex(p, len(rows[0]), "probabilities") for p in probabilities)
        if len(witnesses) != 3 * n:
            raise ValueError(f"expected {3 * n} branch distributions")

    cells = []
    for order in range(3):
        for j in range(n):
            left, right = Fraction(j, n), Fraction(j + 1, n)
            vertices = region_vertices(order, left, right, precision)
            if probabilities is None:
                p = region_candidate(rows, vertices, steps)
            else:
                p = witnesses[len(cells)]
            lower = _margin(_row_bounds(rows, p, precision), vertices)
            if probabilities is None:
                fallback = _margin(common_bounds, vertices)
                if fallback > lower:
                    p, lower = common, fallback
            cells.append(EuclideanCutCell(order, left, right, p, lower))
    margin = min(cell.margin_lower for cell in cells)
    status = "certified" if margin >= 0 else "undecided"
    return EuclideanCutResult(status, margin, tuple(cells))
