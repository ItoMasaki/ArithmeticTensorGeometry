"""Exact four-site comparison by a tree with one balanced cut."""

from collections.abc import Iterable
from dataclasses import dataclass
from functools import cmp_to_key

import sympy as sp

from .exact import _points, distance, half_perimeter_exact, sign
from .product import _integer


def _sites(sites: Iterable[int]) -> frozenset[int]:
    indices = tuple(_integer(i, "site", 0) for i in sites)
    subset = frozenset(indices)
    if any(i >= 4 for i in subset) or len(subset) != len(indices):
        raise ValueError("expected distinct site indices from 0 to 3")
    return subset


@dataclass(frozen=True)
class ExactFourSiteBound:
    """Planar widths and a tree lower bound on all 16 subsets.

    In the ordering given by `order`, the three opposite edge sums and
    balanced cut weights refer to 01|23, 02|13 and 03|12, respectively.
    Both `singleton_weights` and the first four entries of `tree_weights`
    use the original site indices. The last tree weight belongs to
    `balanced_cut` and its complement.
    """

    order: tuple[int, int, int, int]
    opposite_sums: tuple[sp.Expr, sp.Expr, sp.Expr]
    scale: sp.Expr
    balanced_weights: tuple[sp.Expr, sp.Expr, sp.Expr]
    singleton_weights: tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr]
    factor: sp.Expr
    tree_weights: tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr, sp.Expr]

    @property
    def balanced_cut(self) -> tuple[int, int]:
        """Original indices on the side containing site zero."""
        return self.order[:2]

    def tree_width(self, sites: Iterable[int]) -> sp.Expr:
        """Evaluate the tree on a subset of the original four indices."""
        indices = _sites(sites)
        if len(indices) <= 1:
            return sp.S.Zero
        value = sp.Add(*(self.tree_weights[i] for i in indices))
        if 0 < len(indices.intersection(self.balanced_cut)) < len(indices):
            value += self.tree_weights[4]
        return value

    def crossing_penalty(self, demands: Iterable[tuple[Iterable[int], int]]) -> sp.Expr:
        """Additive error in the demand price bound under modular comparison.

        When the lightest balanced weight vanishes, the demand price is at
        most the supply quote plus this penalty. Each (sites, bits) entry
        uses original indices. A diagonal receives all its pair bits and
        half the bits of each triple containing it. Other supports add zero.
        """
        if sign(self.balanced_weights[2]):
            raise ValueError("crossing_penalty requires zero lightest balanced weight")
        i0, i1, i2, i3 = self.order
        diagonals = ({i0, i3}, {i1, i2})
        twice_load = [0, 0]
        for sites, bits in demands:
            support = _sites(sites)
            bits = _integer(bits, "bits", 0)
            if len(support) in (2, 3):
                for n, diagonal in enumerate(diagonals):
                    if diagonal <= support:
                        twice_load[n] += bits * (4 - len(support))
        _, B, C = self.opposite_sums
        return (C - B) * sp.Rational(min(twice_load), 2)


def _smaller(x: sp.Expr, y: sp.Expr) -> sp.Expr:
    return x if sign(x - y) <= 0 else y


def four_site_bound_exact(points) -> ExactFourSiteBound:
    """Compute a tree of equal scale with width W/factor ≤ W_tree ≤ W.

    W is the half perimeter on each subset. The four sites may coincide.
    Ties among opposite edge sums retain the input order of the partners
    of site zero. An undecidable symbolic comparison raises ValueError.
    """
    points = _points(points)
    if len(points) != 4:
        raise ValueError("four_site_bound_exact requires exactly four points")

    def dist(i, j):
        return distance(points[i], points[j])

    sums = (dist(0, 1) + dist(2, 3), dist(0, 2) + dist(1, 3), dist(0, 3) + dist(1, 2))
    ranks = sorted(range(3), key=cmp_to_key(lambda i, j: sign(sums[i] - sums[j])))
    order = (0, *(i + 1 for i in ranks))
    A, B, C = (sums[i] for i in ranks)
    scale = half_perimeter_exact(points)
    a, b, c = ((B + C) / 2 - scale, (A + C) / 2 - scale, (A + B) / 2 - scale)
    singletons = tuple(
        scale - half_perimeter_exact(points[:i] + points[i + 1:]) for i in range(4)
    )

    # With c = 0 the two other constraints are redundant, and the
    # all-coincident placement must be handled before forming any ratio.
    factor = sp.S.One if sign(B) == 0 else C / B
    if sign(c):
        for candidate in (1 + 2*b / (C + 2*c), 1 + c / (2*b + c)):
            if sign(candidate - factor) > 0:
                factor = candidate

    factor = sp.cancel(factor)
    p = 1 - 1 / factor
    t = sp.expand_mul(_smaller(c, p * (b + c)))
    v = sp.expand_mul(_smaller(b - t, p * dist(0, order[3]) / 2))
    # Redistribute two balanced cuts onto the four singleton cuts.
    # The pair 03 in the sorted placement loses 2v units of width.
    weights = list(singletons)
    for i in (0, order[3]):
        weights[i] += b - t + c/2 - v
    for i in order[1:3]:
        weights[i] += c/2 + v
    return ExactFourSiteBound(
        order, (A, B, C), scale, (a, b, c), singletons, factor,
        (*weights, a - b + 2*t - c),
    )
