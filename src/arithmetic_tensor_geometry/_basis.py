"""Deterministic changes of local bases for small tensor searches."""

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

from .certificates import DiagonalWitness, _apply_axis


def _pivot_frame(tensor, axis):
    """Choose a column basis C and its left inverse L. C L fixes this unfolding."""
    width = tensor.shape[axis]
    matrix = sp.Matrix(np.moveaxis(tensor, axis, 0).reshape(width, -1).tolist())
    domain = DomainMatrix.from_Matrix(matrix).to_field()
    cols = domain.rref()[1]
    rows = domain.transpose().rref()[1]
    basis = matrix[:, list(cols)]
    inverse = basis[list(rows), :].inv() * sp.eye(width)[list(rows), :]
    return inverse, basis


def _frames(array):
    if all(d == 2 for d in array.shape):
        hadamard = sp.Matrix([[1, 1], [1, -1]])
        yield "hadamard", [(hadamard, hadamard / 2)] * array.ndim
    yield "pivot", [_pivot_frame(array, i) for i in range(array.ndim)]


def transformed(array):
    # Exact row reduction of every unfolding is optional, not the seed search.
    if array.ndim < 3 or array.size > 4096 or max(array.shape) > 32:
        return
    for method, frames in _frames(array):
        core = array
        for axis, (left, _) in enumerate(frames):
            core = _apply_axis(core, left, axis)
        core = np.fromiter((sp.expand(x) for x in core.flat),
                           dtype=object, count=core.size).reshape(core.shape)
        if core.shape != array.shape or not np.array_equal(array, core):
            yield method, frames, core


def lift(witness, method, frames, *, lower):
    """Compose maps to refer to the original input. The caller replays them."""
    maps = tuple(
        m * left if lower else basis * m
        for m, (left, basis) in zip(witness.maps, frames)
    )
    return DiagonalWitness(witness.support, witness.size, maps, method + "/" + witness.method)
