"""Replayable local linear maps for upper and lower spectral bounds."""

from dataclasses import dataclass
from itertools import product
from math import prod

import numpy as np
import sympy as sp

from .exact import exact_number, exact_points, half_perimeter_exact, log2_exact
from .linear import _is_integer
from .product import _integer


def _scalar(value):
    """Return a canonical Gaussian rational. Never parse text as an expression."""
    if _is_integer(value):
        return sp.Integer(int(value))
    if isinstance(value, (complex, np.complexfloating)):
        return exact_number(value.real) + sp.I * exact_number(value.imag)
    if isinstance(value, sp.Expr) and value.is_number and value.is_finite:
        re, im = sp.expand(value).as_real_imag()
        if isinstance(re, (sp.Rational, sp.Float)) and isinstance(im, (sp.Rational, sp.Float)):
            return sp.Rational(re) + sp.I * sp.Rational(im)
    else:
        real = exact_number(value)
        if isinstance(real, sp.Rational):
            return real
    raise ValueError("tensor entries and maps must have rational real and imaginary parts")


def _array(tensor, max_entries):
    limit = _integer(max_entries, "max_entries")
    # Keep torch optional. Replay also accepts tensors on accelerators or
    # attached to a gradient graph, without an implicit NumPy conversion.
    if hasattr(tensor, "detach") and hasattr(tensor, "numel"):
        if tensor.numel() > limit:
            raise ValueError("tensor exceeds max_entries")
        tensor = tensor.detach().cpu().tolist()
    array = np.asarray(tensor, dtype=object)
    if not array.ndim or not array.size:
        raise ValueError("expected a nonempty tensor with at least one axis")
    if array.size > limit:
        raise ValueError("tensor exceeds max_entries")
    return np.fromiter((_scalar(x) for x in array.flat), dtype=object,
                       count=array.size).reshape(array.shape)


def _matrix(matrix):
    data = np.asarray(matrix, dtype=object)
    if data.ndim != 2 or not data.size:
        raise ValueError("each local map must be a nonempty matrix")
    return sp.ImmutableMatrix(*data.shape, [_scalar(x) for x in data.flat])


def _apply_axis(values, matrix, axis):
    """Contract only nonzero matrix entries, with no conjugation."""
    source = np.moveaxis(values, axis, 0)
    result = np.full((matrix.rows, *source.shape[1:]), sp.S.Zero, dtype=object)
    for (i, j), weight in matrix.todok().items():
        result[i] = result[i] + (source[j] if weight == 1 else source[j] * weight)
    return np.moveaxis(result, 0, axis)


def _columns(matrix):
    cells = [[] for _ in range(matrix.cols)]
    for (i, j), weight in matrix.todok().items():
        cells[j].append((i, weight))
    return cells


@dataclass(frozen=True)
class DiagonalWitness:
    """A shared label and one (output, input) local map at each site.

    For a lower bound the maps send T to a diagonal. For an upper bound
    they send that diagonal to T. A site outside support uses dimension one
    on the diagonal side, even when its tensor dimension is larger.
    """

    support: tuple[int, ...]
    size: int
    maps: tuple[sp.ImmutableMatrix, ...]
    method: str = "supplied"

    def __post_init__(self):
        support = tuple(sorted(_integer(i, "site", 0) for i in self.support))
        matrices = tuple(_matrix(m) for m in self.maps)
        if not support or len(set(support)) != len(support) or support[-1] >= len(matrices):
            raise ValueError("support must be a nonempty subset of the axes")
        object.__setattr__(self, "support", support)
        object.__setattr__(self, "size", _integer(self.size, "size"))
        object.__setattr__(self, "maps", matrices)

    @property
    def shape(self):
        return tuple(self.size if i in self.support else 1 for i in range(len(self.maps)))

    def price(self, points):
        """Exact Δ(support) log₂(size), valid as a bound after verification."""
        sites = exact_points(points)
        if len(sites) != len(self.maps):
            raise ValueError("expected one point per map")
        return half_perimeter_exact(sites[i] for i in self.support) * log2_exact(self.size)

    def _lower(self, array):
        if len(self.maps) != array.ndim:
            return False
        for m, rows, cols in zip(self.maps, self.shape, array.shape):
            if m.shape != (rows, cols) or rows > cols:
                return False
        # Project spectators before larger modes. Each intermediate fits the input.
        output = array
        for axis in sorted(range(array.ndim), key=lambda i: self.shape[i]):
            output = _apply_axis(output, self.maps[axis], axis)
        for j in range(self.size):
            coordinate = tuple(j if i in self.support else 0 for i in range(array.ndim))
            if sp.expand(output[coordinate]) != 1:
                return False
            output[coordinate] = sp.S.Zero
        return all(x == 0 or sp.expand(x) == 0 for x in output.flat)

    def _upper(self, array):
        if len(self.maps) != array.ndim:
            return False
        if any(m.shape != (rows, cols) for m, rows, cols in zip(
            self.maps, array.shape, self.shape
        )):
            return False
        # Reconstruct the CP sum directly. Avoid allocating size**len(support).
        columns = [_columns(matrix) for matrix in self.maps]
        residual = array.copy()
        for j in range(self.size):
            factors = [cols[j if i in self.support else 0] for i, cols in enumerate(columns)]
            for term in product(*factors):
                key, values = zip(*term)
                residual[key] -= prod(values)
        return all(x == 0 or sp.expand(x) == 0 for x in residual.flat)

    def certifies_lower(self, tensor, *, max_entries=100_000) -> bool:
        """Test T → D by checking the entire image, including off-diagonal zeros."""
        return self._lower(_array(tensor, max_entries))

    def certifies_upper(self, tensor, *, max_entries=100_000) -> bool:
        """Test D → T by reconstructing and comparing every entry."""
        return self._upper(_array(tensor, max_entries))
