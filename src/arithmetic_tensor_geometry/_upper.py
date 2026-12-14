"""CP upper witnesses with optional fixed vectors on separable sites."""

from itertools import combinations, islice

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

from .certificates import DiagonalWitness


def _remove_spectators(tensor):
    """Split off rank-one axes, normalizing their factor at a nonzero pivot."""
    pivot = next(key for key in np.ndindex(tensor.shape) if tensor[key] != 0)
    fixed = {}
    for axis, dim in enumerate(tensor.shape):
        if len(fixed) == tensor.ndim - 1:
            break  # keep one site for the scale, also for a simple tensor
        view = np.moveaxis(tensor, axis, 0)
        base = view[pivot[axis]]
        rest = pivot[:axis] + pivot[axis + 1:]
        factors = []
        for row in range(dim):
            weight = sp.expand(sp.S.One * view[row][rest] / tensor[pivot])
            if row != pivot[axis] and any(
                x != sp.expand(weight * y) for x, y in zip(view[row].flat, base.flat)
            ):
                break
            factors.append(weight)
        else:
            fixed[axis] = sp.ImmutableMatrix(factors)
    support = tuple(i for i in range(tensor.ndim) if i not in fixed)
    key = tuple(pivot[i] if i in fixed else slice(None) for i in range(tensor.ndim))
    return tensor[key], support, fixed


def _matrix_terms(block):
    """Pivot columns times nonzero RREF rows, over Q or Q(i)."""
    matrix = sp.Matrix(block.tolist())
    reduced, pivots = DomainMatrix.from_Matrix(matrix).to_field().rref()
    rows = reduced.to_Matrix()
    for j, column in enumerate(pivots):
        yield tuple(matrix[:, column]), tuple(rows[j, :])


def _terms(core, free):
    """Fix all but one or two axes. Each block supplies one or more CP terms."""
    others = tuple(i for i in range(core.ndim) if i not in free)
    view = core.transpose(others + free)
    for position in np.ndindex(view.shape[:len(others)]):
        block = view[position]
        if not block.any():
            continue
        vectors = ((block,),) if len(free) == 1 else _matrix_terms(block)
        for columns in vectors:
            term = dict(zip(others, position))
            term.update(zip(free, columns))
            yield term


def _witness(core, support, fixed, terms, method):
    # Each non-free axis contributes a coordinate vector to the outer product.
    maps = dict(fixed)
    for i, axis in enumerate(support):
        matrix = np.zeros((core.shape[i], len(terms)), dtype=object)
        for j, term in enumerate(terms):
            value = term[i]
            if isinstance(value, int):
                matrix[value, j] = 1
            else:
                matrix[:, j] = value
        maps[axis] = sp.ImmutableMatrix(matrix.tolist())
    ordered = tuple(maps[i] for i in range(len(maps)))
    return DiagonalWitness(support, len(terms), ordered, method)


def upper_candidates(tensor, budget):
    """Yield a seed followed by strict improvements, one pair per extra trial.

    The input is a nonzero array of exact scalars. A two-site core always
    uses matrix rank. For a larger core, even if the budget is zero, a
    decomposition into nonzero fibers is available without rank searches.
    """
    core, support, fixed = _remove_spectators(tensor)
    if core.ndim <= 2:
        terms = list(_terms(core, tuple(range(core.ndim))))
        method = "matrix-rank" if core.ndim == 2 else "simple"
        yield _witness(core, support, fixed, terms, method)
        return

    mask = core != 0
    axis = min(range(core.ndim), key=lambda i: np.count_nonzero(mask.any(axis=i)))
    terms = list(_terms(core, (axis,)))
    best = len(terms)
    yield _witness(core, support, fixed, terms, "fibers")

    pairs = sorted(combinations(range(core.ndim), 2),
                   key=lambda ij: core.shape[ij[0]] * core.shape[ij[1]], reverse=True)
    for pair in pairs[:budget]:
        if best <= 2:
            break  # the core has no rank-one axes
        if np.count_nonzero(mask.any(axis=pair)) >= best:
            continue  # each nonzero slice needs at least one term
        trial = list(islice(_terms(core, pair), best))
        if len(trial) < best:
            best = len(trial)
            yield _witness(core, support, fixed, trial, "matrix-slices")
