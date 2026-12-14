"""Finite abelian code tensors and their translates (Appendix A)."""

from collections.abc import Iterable
from dataclasses import dataclass, field
from functools import cached_property
from itertools import accumulate
from math import prod

import numpy as np
from sympy import Matrix, diag
from sympy.matrices.normalforms import hermite_normal_form

from .exact import ExactSharedProduct, evaluate, exact_points, gaussian_cut_cost
from .linear import _cut, _is_integer
from .product import SharedProduct, _integer


def _row(values, moduli):
    try:
        row = tuple(values)
    except TypeError as exc:
        raise ValueError("each generator and offset must be a flat row") from exc
    if len(row) != len(moduli) or not all(map(_is_integer, row)):
        raise ValueError("expected one integer per cyclic factor")
    return tuple(int(v) % m for v, m in zip(row, moduli))


def _group(moduli):
    if _is_integer(moduli):
        moduli = (moduli,)
    try:
        group = tuple(_integer(m, "modulus") for m in moduli)
    except TypeError as exc:
        raise ValueError("a site must have a modulus or a tuple of moduli") from exc
    if not group:
        raise ValueError("use modulus 1 for a trivial group")
    return group


@dataclass(frozen=True)
class AbelianCode:
    """Indicator tensor of a subgroup or affine coset of finite abelian groups.

    Each site uses a cyclic modulus or a tuple of cyclic moduli. Generators
    and the optional offset are flat rows, one integer per cyclic factor,
    concatenated in site order. Within a site the last factor varies fastest.
    Empty generators give the singleton containing the offset.
    """

    points: tuple
    moduli: tuple
    generators: tuple
    offset: tuple | None = field(default=None, kw_only=True)

    def __post_init__(self):
        points = exact_points(self.points)
        groups = tuple(_group(m) for m in self.moduli)
        if len(groups) != len(points):
            raise ValueError("expected one group per site")
        orders = tuple(m for group in groups for m in group)
        rows = dict.fromkeys(_row(row, orders) for row in self.generators)
        offset = (0,) * len(orders) if self.offset is None else _row(self.offset, orders)
        object.__setattr__(self, "points", points)
        object.__setattr__(self, "moduli", groups)
        object.__setattr__(self, "generators", tuple(row for row in rows if any(row)))
        object.__setattr__(self, "offset", offset)
        object.__setattr__(self, "_orders", orders)
        object.__setattr__(self, "_starts", tuple(accumulate(map(len, groups), initial=0)))

    @classmethod
    def from_shared_product(cls, product: ExactSharedProduct | SharedProduct) -> "AbelianCode":
        """Embed each label as a cyclic diagonal in the same grouped basis."""
        if not isinstance(product, (ExactSharedProduct, SharedProduct)):
            raise TypeError("expected a shared-index product")
        incident = [[] for _ in product.points]
        for j, index in enumerate(product.indices):
            for i in index.sites:
                incident[i].append(j)
        groups = [
            tuple(product.indices[j].dimension for j in labels) or (1,)
            for labels in incident
        ]
        # A site with no incident label carries a one-dimensional unit factor.
        factors = [j for labels in incident for j in (labels or [None])]
        rows = [
            tuple(int(j == k) for k in factors) for j in range(len(product.indices))
        ]
        return cls(product.points, groups, rows)

    @property
    def shape(self) -> tuple[int, ...]:
        return tuple(map(prod, self.moduli))

    def _basis(self, factors):
        # The lifted subgroup is the lattice spanned by the period columns
        # and generator columns. Its index in Z^k is the HNF determinant.
        lattice = diag(*(self._orders[i] for i in factors))
        if self.generators:
            columns = Matrix([[g[i] for g in self.generators] for i in factors])
            lattice = lattice.row_join(columns)
        return hermite_normal_form(lattice)

    @cached_property
    def _full_basis(self):
        return self._basis(range(len(self._orders)))

    @cached_property
    def nnz(self) -> int:
        """Cardinality of the subgroup, unchanged under affine translation."""
        return prod(self._orders) // int(prod(self._full_basis.diagonal()))

    def projection_size(self, sites: Iterable[int]) -> int:
        """Compute |pi_sites(C)| by lattice index, without listing codewords."""
        axes = tuple(_integer(i, "site", 0) for i in sites)
        if len(set(axes)) != len(axes) or any(i >= len(self.points) for i in axes):
            raise ValueError("expected distinct sites of the code")
        if not axes:
            return 1
        if len(axes) == len(self.points):
            return self.nnz
        factors = [j for i in axes for j in range(self._starts[i], self._starts[i + 1])]
        ambient = prod(self._orders[j] for j in factors)
        return ambient // int(prod(self._basis(factors).diagonal()))

    def cut_rank(self, left: Iterable[int]) -> int:
        """Exact matrix rank across the cut, using the subgroup projection formula."""
        side = _cut(left, len(self.points))
        other = (i for i in range(len(self.points)) if i not in side)
        return self.projection_size(side) * self.projection_size(other) // self.nnz

    def cost_exact(self):
        """Common spectral value from the planar Gaussian cut formula."""
        return gaussian_cut_cost(self.points, self.cut_rank)

    def cost(self, digits: int = 50):
        """Numerical value at the requested decimal precision."""
        return evaluate(self.cost_exact(), digits)

    def dense(self, *, max_entries: int = 1_000_000) -> np.ndarray:
        """Materialize one entry per codeword, even with dependent generators."""
        if prod(self.shape) > _integer(max_entries, "max_entries"):
            raise ValueError("tensor exceeds max_entries; use cut_rank() or cost_exact()")
        tensor = np.zeros(self.shape, dtype=np.int64)
        # For upper triangular H, use coefficients 0 <= c_j < order_j / H_jj.
        # Two choices differ modulo the periods at their LAST differing index.
        # The number of choices is |C|, so these representatives are complete.
        h = self._full_basis
        number = np.arange(self.nnz, dtype=np.int64)
        coefficients = {}
        for j, modulus in enumerate(self._orders):
            radix = modulus // int(h[j, j])
            if radix > 1:
                coefficients[j] = number % radix
                number //= radix
        positions = np.zeros(self.nnz, dtype=np.int64)
        for i, modulus in enumerate(self._orders):
            value = self.offset[i]
            for j, coefficient in coefficients.items():
                if h[i, j]:
                    value = value + int(h[i, j]) * coefficient
            positions *= modulus
            positions += value % modulus
        tensor.flat[positions] = 1
        return tensor
