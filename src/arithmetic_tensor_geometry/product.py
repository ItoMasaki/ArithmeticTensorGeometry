"""A compact product of independent diagonal tensors on a planar placement."""

from collections.abc import Iterable
from dataclasses import dataclass
from math import cos, fsum, log2, pi, prod, sin

import numpy as np

from .geometry import Point, half_perimeter, normalize_points
from .linear import _cut, _is_integer


def _integer(value, name: str, minimum: int = 1) -> int:
    if not _is_integer(value) or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return int(value)


@dataclass(frozen=True)
class SharedIndex:
    """One independent label taking 'dimension' values at every listed site."""

    sites: tuple[int, ...]
    dimension: int

    def __post_init__(self):
        sites = tuple(_integer(i, "site", 0) for i in self.sites)
        if not sites or len(set(sites)) != len(sites):
            raise ValueError("sites must be nonempty and contain no duplicates")
        object.__setattr__(self, "sites", tuple(sorted(sites)))
        object.__setattr__(self, "dimension", _integer(self.dimension, "dimension"))


class _GroupedProduct:
    """Basis layout shared by numeric and symbolic placements."""

    def _validate_indices(self):
        indices = tuple(self.indices)
        for index in indices:
            if not isinstance(index, SharedIndex):
                raise TypeError("expected SharedIndex objects")
            if index.sites[-1] >= len(self.points):
                raise ValueError("site is outside the placement")
        object.__setattr__(self, "indices", indices)

    @property
    def shape(self) -> tuple[int, ...]:
        sizes = [1] * len(self.points)
        for index in self.indices:
            for site in index.sites:
                sizes[site] *= index.dimension
        return tuple(sizes)

    @property
    def nnz(self) -> int:
        """Every assignment of labels gives a different entry equal to one."""
        return prod(index.dimension for index in self.indices)

    def cut_rank(self, left: Iterable[int]) -> int:
        """Exact matrix rank across a nontrivial cut, without materialization."""
        side = set(_cut(left, len(self.points)))
        return prod(
            index.dimension
            for index in self.indices
            if 0 < len(side.intersection(index.sites)) < len(index.sites)
        )

    def __mul__(self, other):
        """Tensor product with local factors grouped in left-to-right order."""
        if type(other) is not type(self):
            return NotImplemented
        if self.points != other.points:
            raise ValueError("products require the same ordered placement")
        return type(self)(self.points, self.indices + other.indices)

    def power(self, n: int):
        """Grouped tensor power. The zeroth power has all local dimensions one."""
        return type(self)(self.points, self.indices * _integer(n, "n", 0))

    def dense(self, *, max_entries: int = 1_000_000) -> np.ndarray:
        """Materialize a small int64 tensor. The last incident label varies fastest."""
        shape = self.shape
        if prod(shape) > _integer(max_entries, "max_entries"):
            raise ValueError("tensor exceeds max_entries; use cost() or cut_rank()")
        out = np.zeros(shape, dtype=np.int64)
        # Decode each global assignment, then pack only the digits seen by each site.
        assignments = np.arange(self.nnz)
        coords = [np.zeros_like(assignments) for _ in shape]
        stride = self.nnz
        for index in self.indices:
            d = index.dimension
            stride //= d
            digit = (assignments // stride) % d
            for site in index.sites:
                coords[site] *= d
                coords[site] += digit
        out[tuple(coords)] = 1
        return out


@dataclass(frozen=True)
class SharedProduct(_GroupedProduct):
    """A product Y with one grouped axis per point, in placement order."""

    points: tuple[Point, ...]
    indices: tuple[SharedIndex, ...]

    def __post_init__(self):
        points = normalize_points(self.points)
        if len(set(points)) != len(points):
            raise ValueError("use one site per distinct point, grouping all its labels")
        object.__setattr__(self, "points", points)
        self._validate_indices()

    def cost(self) -> float:
        """Planar cost w(Y), in bits times the chosen unit of length."""
        return fsum(
            half_perimeter(self.points[i] for i in index.sites) * log2(index.dimension)
            for index in self.indices
            if index.dimension > 1
        )

    def projected_cost(self, directions: int = 1024) -> float:
        """Estimate w by integrating log cut ranks over lines via midpoint quadrature.

        At a fixed angle, the cut is constant between consecutive projected
        sites. Each shared label contributes over its whole projected width.
        Cauchy's perimeter formula integrates this width over a half-turn.
        """
        directions = _integer(directions, "directions")
        if len(self.points) == 1:
            return 0.0

        def sweep(angle):
            c, s = cos(angle), sin(angle)
            order = sorted((x * c + y * s, i) for i, (x, y) in enumerate(self.points))
            left = set()
            for (a, i), (b, _) in zip(order, order[1:]):
                left.add(i)
                if b > a:
                    yield (b - a) * log2(self.cut_rank(left))

        step = pi / directions
        return step / 2 * fsum(
            fsum(sweep((j + 0.5) * step)) for j in range(directions)
        )
