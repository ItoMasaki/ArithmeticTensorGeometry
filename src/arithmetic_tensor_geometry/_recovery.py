"""Recover exact diagonal witnesses from numerical local maps."""

from math import prod

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

from .certificates import DiagonalWitness


def _normalize(maps, axis, lower):
    # Use columns for CP factors and transposed extraction maps. Absorb
    # each term's scale, including any spectator scalars, into one factor.
    dtype = np.result_type(np.float64, *(m.dtype for m in maps))
    factors = [np.array(m.T if lower else m, dtype=dtype, copy=True) for m in maps]
    for i, factor in enumerate(factors):
        if i == axis:
            continue
        magnitudes = np.abs(factor)
        # Prefer the first near-maximum to stabilize signs in tied directions.
        rows = (magnitudes >= 0.95 * magnitudes.max(axis=0)).argmax(axis=0)
        scale = factor[rows, np.arange(factor.shape[1])]
        scale[scale == 0] = 1
        factor /= scale
        factors[axis] *= scale
    return factors


def _round(matrix, limit):
    def rational(x):
        if limit == 1:
            return sp.Integer(round(float(x)))
        return sp.Rational(float(x)).limit_denominator(limit)

    values = [rational(z.real) + sp.I * rational(z.imag) for z in matrix.flat]
    return np.array(values, dtype=object).reshape(matrix.shape)


def _refit(array, factors, axis, lower):
    """Solve X B = Y for the remaining map X over Q(i), without conjugation."""
    n, size = factors[axis].shape
    others = [(i, m) for i, m in enumerate(factors) if i != axis]
    width = prod(m.shape[int(lower)] for _, m in others)
    # Limit the augmented system. For larger problems try the rounded factor.
    if (n + size) * width > 8192 or max(n, size) > 64:
        return factors[axis]
    if lower:
        values = array
        for i, m in others:
            values = np.moveaxis(np.tensordot(m.T, values, axes=(1, i)), 0, i)
        b = np.moveaxis(values, axis, 0).reshape(n, width)
        # Unfold the target diagonal, whose spectator axes have length one.
        y = np.zeros((size, width), dtype=object)
        stride = (width - 1) // (size - 1) if size > 1 else 0
        for j in range(size):
            y[j, j * stride] = 1
    else:
        b = np.ones((size, 1), dtype=object)
        for _, m in others:
            b = (b[:, :, None] * m.T[:, None, :]).reshape(size, -1)
        y = np.moveaxis(array, axis, 0).reshape(n, width)

    # Each column of X.T solves a system with the same left-hand side B.T.
    augmented = sp.Matrix(np.concatenate((b, y)).T.tolist())
    reduced, pivots = DomainMatrix.from_Matrix(augmented).to_field().rref()
    if any(p >= b.shape[0] for p in pivots):
        return None  # Inconsistent augmented system.
    solution = np.full((b.shape[0], y.shape[0]), sp.S.Zero, dtype=object)
    rows = reduced.to_Matrix()
    for row, pivot in enumerate(pivots):
        solution[pivot] = list(rows[row, b.shape[0]:])
    return solution if lower else solution.T


def recover(array, maps, support, *, lower, max_denominator) -> DiagonalWitness | None:
    """Propose bounded-denominator directions, then check every exact entry."""
    axis = support[0]
    with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
        normalized = _normalize(maps, axis, lower)
    if not all(np.isfinite(m).all() for m in normalized):
        return None
    size = normalized[axis].shape[1]
    for limit in dict.fromkeys((1, max_denominator)):
        factors = [_round(m, limit) for m in normalized]
        solved = _refit(array, factors, axis, lower)
        if solved is None:
            continue
        factors[axis] = solved
        # A simultaneous permutation preserves the shared diagonal.
        order = sorted(range(size), key=lambda j: tuple(z.as_real_imag() for z in solved[:, j]))
        for i in support:
            factors[i] = factors[i][:, order]
        exact = tuple(m.T if lower else m for m in factors)
        witness = DiagonalWitness(support, size, exact, "torch-local" if lower else "torch-cp")
        valid = witness._lower(array) if lower else witness._upper(array)
        if valid:
            return witness
    return None
