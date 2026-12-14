"""Extract diagonal labels from a nonzero tensor by exact local maps."""

from collections import deque
from itertools import combinations, product

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

from .certificates import DiagonalWitness


def _selector(width, columns, scales=None):
    """One (possibly scaled) basis covector per output row."""
    return sp.ImmutableMatrix(
        len(columns), width,
        lambda i, j: (1 if scales is None else scales[i]) if j == columns[i] else 0,
    )


def _coordinate_witness(tensor, support, chosen):
    # Divide each retained coefficient out once, on the first active axis.
    scales = [sp.expand(sp.S.One / tensor[key]) for key in chosen]
    maps = []
    for axis, width in enumerate(tensor.shape):
        columns = [key[axis] for key in chosen] if axis in support else [chosen[0][axis]]
        maps.append(_selector(width, columns, scales if axis == support[0] else None))
    return DiagonalWitness(support, len(chosen), tuple(maps), "coordinate")


def _coordinate_trials(tensor):
    """Depth-first search for induced matchings on three or more active axes."""
    if sum(n > 1 for n in tensor.shape) < 3:
        return
    entries = np.argwhere(tensor)

    for k, row in enumerate(entries):
        stack = [((tuple(map(int, row)),), (), k + 1)]
        while stack:
            chosen, active, index = stack.pop()
            if index >= len(entries):
                continue
            stack.append((chosen, active, index + 1))
            key = tuple(map(int, entries[index]))
            changed = tuple(i for i, (a, b) in enumerate(zip(chosen[0], key)) if a != b)
            if len(changed) < 3 or (active and changed != active):
                yield None
                continue
            if any(key[i] == other[i] for other in chosen[1:] for i in changed):
                yield None
                continue
            trial = chosen + (key,)
            # Disjoint coordinates are insufficient: every other entry of the
            # selected Cartesian product must vanish. A conflict persists in
            # all supersets, which lets the search prune this entire branch.
            axes = [col if i in changed else col[:1] for i, col in enumerate(zip(*trial))]
            if np.count_nonzero(tensor[np.ix_(*axes)]) != len(trial):
                yield None
                continue
            yield changed, trial
            if len(trial) < min(tensor.shape[i] for i in changed):
                stack.append((trial, changed, index + 1))


def _pair_trials(tensor):
    """Visit the origin slice of each pair, then a sum and the other slices."""
    axes = range(tensor.ndim)
    slices = {}
    for i, j in combinations(axes, 2):
        if min(tensor.shape[i], tensor.shape[j]) < 2:
            continue
        rest = tuple(k for k in axes if k != i and k != j)
        # Iterators are interleaved so later pairs also get a chance.
        slices[i, j] = (rest, product(*(range(tensor.shape[k]) for k in rest)))
    best = {}
    round_number = 0
    while slices:
        for pair, (rest, positions) in list(slices.items()):
            i, j = pair
            if round_number == 1 and any(tensor.shape[k] > 1 for k in rest):
                fixed = None
                block = tensor.sum(axis=rest)
            else:
                coords = next(positions, None)
                if coords is None:
                    del slices[pair]
                    continue
                fixed = dict(zip(rest, coords))
                block = tensor[tuple(fixed.get(k, slice(None)) for k in axes)]
            # Pivot rows and columns define a nonsingular minor B. The two
            # local maps are B^{-1} times row selection and column selection.
            matrix = sp.Matrix(block.tolist())
            domain = DomainMatrix.from_Matrix(matrix).to_field()
            cols = domain.rref()[1]
            size = len(cols)
            if size <= best.get(pair, 1):
                yield None
                continue
            best[pair] = size
            if size == min(tensor.shape[i], tensor.shape[j]):
                del slices[pair]
            rows = domain.transpose().rref()[1]
            inverse = matrix.extract(rows, cols).inv()
            maps = [None] * tensor.ndim
            maps[i] = sp.ImmutableMatrix(inverse * _selector(tensor.shape[i], rows))
            maps[j] = _selector(tensor.shape[j], cols)
            for k in rest:
                maps[k] = (sp.ImmutableMatrix.ones(1, tensor.shape[k]) if fixed is None
                           else _selector(tensor.shape[k], [fixed[k]]))
            yield DiagonalWitness(pair, size, tuple(maps), "matrix")
        round_number += 1


def lower_candidates(tensor, budget):
    """Seed plus improvements per support in at most budget extra trials."""
    first = tuple(map(int, np.unravel_index(np.argmax(tensor.astype(bool)), tensor.shape)))
    yield _coordinate_witness(tensor, tuple(range(tensor.ndim)), (first,))
    if budget == 0:
        return
    # Keep only the largest induced matching per support before building maps.
    matches = {}
    active = tuple(i for i, n in enumerate(tensor.shape) if n > 1)
    trials = deque([_pair_trials(tensor), _coordinate_trials(tensor)])
    while trials and budget:
        stream = trials.popleft()
        try:
            trial = next(stream)
        except StopIteration:
            continue
        trials.append(stream)
        budget -= 1
        if trial is None:
            continue
        if isinstance(trial, DiagonalWitness):
            yield trial
        else:
            support, chosen = trial
            if len(chosen) > len(matches.get(support, ())):
                matches[support] = chosen
            if support == active and len(chosen) == max(tensor.shape):
                break
    for support, chosen in matches.items():
        yield _coordinate_witness(tensor, support, chosen)
