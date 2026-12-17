"""Euclidean realization and normalized Gaussian width from six distances."""

from collections.abc import Iterable
from dataclasses import dataclass, replace
from functools import cmp_to_key
from itertools import combinations

import sympy as sp

from ._gram_bounds import half_perimeter_bounds, tetrahedron_bounds
from ._gram_factor import gram_factor
from .exact import convex_hull_exact, exact_number, sign
from .product import _FOUR_CUTS, _integer

_PAIRS = tuple(combinations(range(4), 2))


@dataclass(frozen=True)
class ExactFourSiteGram:
    """One of two certificates for the original pair distances.

    A realization has site zero at the origin and uses the fewest possible
    coordinates, including empty tuples for four coincident sites. Otherwise
    obstruction is a zero-sum vector w with w.T * squared_distances * w > 0.
    supplied_width is set only for input given as cut masses.
    """

    squared_distances: sp.ImmutableMatrix
    gram: sp.ImmutableMatrix
    coordinates: tuple[tuple[sp.Expr, ...], ...] | None
    obstruction: tuple[sp.Expr, ...] | None
    supplied_width: sp.Expr | None = None

    @property
    def determinant(self) -> sp.Expr:
        return sp.simplify(self.gram.det())

    @property
    def realizable(self) -> bool:
        return self.coordinates is not None

    @property
    def dimension(self) -> int | None:
        return None if self.coordinates is None else len(self.coordinates[0])

    def fits(self, n: int) -> bool:
        """Can all distances be realized in Euclidean dimension n?"""
        n = _integer(n, "dimension", 0)
        return self.dimension is not None and self.dimension <= n

    @property
    def planar(self) -> bool:
        return self.fits(2)

    @property
    def obstruction_energy(self) -> sp.Expr | None:
        if self.obstruction is None:
            return None
        w = sp.ImmutableMatrix(self.obstruction)
        return sp.simplify((w.T * self.squared_distances * w)[0, 0])

    def _hull_squares(self):
        points = [point + (sp.S.Zero,) * (2 - len(point)) for point in self.coordinates]
        hull = [points.index(point) for point in convex_hull_exact(points)]
        return tuple(self.squared_distances[hull[i-1], j] for i, j in enumerate(hull))

    @property
    def planar_width(self) -> sp.Expr | None:
        """Geometric half-perimeter, defined for realizations of rank at most two."""
        if not self.planar:
            return None
        return sp.simplify(sum(map(sp.sqrt, self._hull_squares())) / 2)

    def _edge_terms(self):
        """Squared length L and exterior cosine N/sqrt(M) on each edge."""
        q = self.squared_distances
        for i, j in _PAIRS:
            k, l = (v for v in range(4) if v != i and v != j)
            length2 = q[i, j]
            u = (q[i, k] + length2 - q[j, k]) / 2
            v = (q[i, l] + length2 - q[j, l]) / 2
            w = (q[i, k] + q[i, l] - q[k, l]) / 2
            # Project the two face directions off ij. The outward normals
            # make the supplementary angle, hence the negated inner product.
            n = u*v - length2*w
            m = (length2*q[i, k] - u**2) * (length2*q[i, l] - v**2)
            yield length2, n, m

    @property
    def gaussian_width(self) -> sp.Expr | None:
        """Exact sqrt(2*pi) times the expected maximum Gaussian projection.

        Use the convex hull in dimensions 0 to 2. In dimension 3 the
        exterior angles are in radians and every edge occurs exactly once.
        Unrealizable distances have no geometric width.
        """
        if self.dimension != 3:
            return self.planar_width
        total = sum(sp.sqrt(length2) * sp.acos(sp.simplify(n / sp.sqrt(m)))
                    for length2, n, m in self._edge_terms())
        return total / (2 * sp.pi)

    def gaussian_width_bounds(self, bits: int = 64) -> tuple[sp.Rational, sp.Rational] | None:
        """Rational enclosure of absolute span at most 2**-bits.

        Requires rational squared distances. The result is None when
        realization fails. All rounding is outward, including for pi.
        """
        bits = _integer(bits, "bits")
        if not self.realizable:
            return None
        if not all(d.is_Rational for d in self.squared_distances):
            raise ValueError("bounds require rational squared distances")
        if self.planar:
            return half_perimeter_bounds(self._hull_squares(), bits)
        return tetrahedron_bounds(tuple(self._edge_terms()), bits)

    @property
    def matches_gaussian_width(self) -> bool | None:
        """Whether the supplied cut profile is geometric.

        None means no cut profile was supplied or equality is unresolved.
        Containment in a numerical interval never certifies equality.
        """
        if self.supplied_width is None:
            return None
        if not self.realizable:
            return False
        delta = sp.expand_mul(self.supplied_width - self.gaussian_width)
        if delta == 0:
            return True
        if delta.is_Rational:
            return False
        if self.supplied_width.is_Rational and all(d.is_Rational for d in self.squared_distances):
            lo, hi = self.gaussian_width_bounds(128)
            if not lo <= self.supplied_width <= hi:
                return False
            return True if lo == hi else None
        if delta.is_algebraic is True:
            return sign(delta) == 0
        return None

    def _half_perimeters(self):
        d = {ij: sp.sqrt(self.squared_distances[ij]) for ij in _PAIRS}
        triangles = tuple(sum(v for ij, v in d.items() if i not in ij) / 2
                          for i in range(4))
        cycles = tuple(sum(v for (i, j), v in d.items() if (i in side) != (j in side)) / 2
                       for side in _FOUR_CUTS[4:])
        return triangles, cycles

    @property
    def cut_width_interval(self) -> tuple[sp.Expr, sp.Expr] | None:
        """All full widths possible for these pairs with nonnegative cut masses.

        The interval is empty exactly when a triangle inequality fails.
        Even a nonempty interval can have a negative Gram determinant.
        """
        triangles, cycles = self._half_perimeters()
        key = cmp_to_key(lambda a, b: sign(a - b))
        lo, hi = max(triangles, key=key), min(cycles, key=key)
        return None if sign(hi - lo) < 0 else (lo, hi)

    def cut_masses(self, width) -> tuple[sp.Expr, ...]:
        """Recover the seven unoriented masses at a prescribed full width."""
        w = _nonnegative(width)
        masses = tuple(map(sp.simplify, self._masses(w)))
        if any(sign(v) < 0 for v in masses):
            raise ValueError("no nonnegative cut masses have the given distances and full width")
        return masses

    def _masses(self, w):
        triangles, cycles = self._half_perimeters()
        return tuple(w - v for v in triangles) + tuple(v - w for v in cycles)

    @property
    def geometric_cut_masses(self) -> tuple[sp.Expr, ...] | None:
        """The seven Gaussian masses, in four_cut_gram_exact order."""
        w = self.gaussian_width
        return None if w is None else self._masses(w)


def _nonnegative(value) -> sp.Expr:
    v = exact_number(value)
    if sign(v) < 0:
        raise ValueError("distances and cut weights must be nonnegative")
    return v


def _edges(data) -> tuple[sp.Expr, ...]:
    message = "expected six distances or a symmetric 4 by 4 matrix with zero diagonal"
    try:
        values = tuple(data.tolist() if isinstance(data, sp.MatrixBase) else data)
        if len(values) == 6:
            return tuple(map(_nonnegative, values))
        if len(values) != 4:
            raise ValueError(message)
        rows = tuple(tuple(map(_nonnegative, row)) for row in values)
    except TypeError as exc:
        raise ValueError(message) from exc
    if any(len(row) != 4 or sign(row[i]) for i, row in enumerate(rows)):
        raise ValueError(message)
    if any(sign(rows[i][j] - rows[j][i]) for i, j in _PAIRS):
        raise ValueError(message)
    return tuple(rows[i][j] for i, j in _PAIRS)


def four_site_gram_exact(distances: Iterable, *, squared: bool = False) -> ExactFourSiteGram:
    """Test distances in order 01, 02, 03, 12, 13, 23 or as a full matrix.

    Set squared=True for squared distances. Floats preserve their stored
    binary values. Use exact integers, fractions or SymPy radicals at a
    rank boundary. No triangle inequality is assumed.
    """
    if not isinstance(squared, bool):
        raise ValueError("squared must be a boolean")
    table = sp.zeros(4)
    for (i, j), d in zip(_PAIRS, _edges(distances)):
        table[i, j] = table[j, i] = d if squared else sp.simplify(d**2)
    gram = sp.ImmutableMatrix(3, 3, lambda i, j: sp.simplify(
        (table[0, i+1] + table[0, j+1] - table[i+1, j+1]) / 2
    ))
    factor, negative = gram_factor(gram)
    if negative is not None:
        # Eliminate the anchor using sum(w) = 0, as in distanceGram_energy.
        w = (sp.simplify(-sum(negative)), *negative)
        return ExactFourSiteGram(table.as_immutable(), gram, None, w)
    origin = (sp.S.Zero,) * factor.cols
    points = (origin, *(tuple(factor.row(i)) for i in range(3)))
    return ExactFourSiteGram(table.as_immutable(), gram, points, None)


def four_cut_gram_exact(weights: Iterable) -> ExactFourSiteGram:
    """Test pair distances from cut masses in order 0, 1, 2, 3, 01, 02, 03.

    Each mass counts both orientations. Realizability here concerns pair
    distances only. Use matches_gaussian_width to test the full profile.
    """
    masses = tuple(map(_nonnegative, weights))
    if len(masses) != len(_FOUR_CUTS):
        raise ValueError("expected seven cut masses")
    edges = (sum(w for w, side in zip(masses, _FOUR_CUTS) if (i in side) != (j in side))
             for i, j in _PAIRS)
    return replace(four_site_gram_exact(edges), supplied_width=sp.simplify(sum(masses)))
