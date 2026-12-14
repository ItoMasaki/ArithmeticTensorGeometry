"""Local tensor maps, bipartite flattenings, and small exact rank tests."""

from collections.abc import Iterable
from math import prod
from numbers import Integral

import numpy as np
from numpy.typing import ArrayLike


def _is_integer(value: object) -> bool:
    return isinstance(value, Integral) and not isinstance(
        value, (bool, np.timedelta64)
    )


def _integers(array: ArrayLike) -> np.ndarray:
    if isinstance(array, np.ndarray) and array.dtype.kind not in "iuO":
        raise TypeError("expected integer entries")
    # Convert before dtype inference can mix large integers with floats or bools.
    values = np.array(array, dtype=object, copy=True)
    for i, value in enumerate(values.flat):
        if not _is_integer(value):
            raise TypeError("expected integer entries")
        values.flat[i] = int(value)
    return values


def _cut(left: Iterable[int], ndim: int) -> tuple[int, ...]:
    axes = tuple(left)
    if not all(_is_integer(i) and 0 <= i < ndim for i in axes):
        raise ValueError("cut axes must be zero-based integers in range")
    if not 0 < len(axes) < ndim or len(set(axes)) != len(axes):
        raise ValueError("expected a nonempty proper subset of axes without repeats")
    return tuple(sorted(map(int, axes)))


def flatten(tensor: ArrayLike, left: Iterable[int]) -> np.ndarray:
    """Group left axes into rows and the rest into columns, each in axis order."""
    values = np.asarray(tensor)
    rows = _cut(left, values.ndim)
    cols = tuple(i for i in range(values.ndim) if i not in rows)
    shape = tuple(prod(values.shape[i] for i in side) for side in (rows, cols))
    return values.transpose(rows + cols).reshape(shape)


def restrict(tensor: ArrayLike, maps: Iterable[ArrayLike]) -> np.ndarray:
    """Apply an (output, input) matrix at each axis, with NumPy dtype rules."""
    result = np.asarray(tensor)
    matrices = tuple(np.asarray(m) for m in maps)
    if len(matrices) != result.ndim:
        raise ValueError("expected one local map per axis")
    for axis, matrix in enumerate(matrices):
        # Consume the next input axis and append its output axis at the end.
        if matrix.ndim != 2 or matrix.shape[1] != result.shape[0]:
            raise ValueError(
                f"expected a matrix with {result.shape[0]} columns at axis {axis}"
            )
        result = np.tensordot(result, matrix, axes=([0], [1]))
    return result


def exact_rank(matrix: ArrayLike) -> int:
    """Rank over Q by fraction-free elimination on a small integer matrix."""
    values = _integers(matrix)
    if values.ndim != 2:
        raise ValueError("expected a matrix")
    m, n = values.shape
    rows = values.tolist()
    rank = 0
    previous = 1
    for col in range(n):
        pivot = next((i for i in range(rank, m) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        top = rows[rank]
        # Bareiss elimination. Division by the preceding pivot is exact.
        for row in rows[rank + 1 :]:
            for j in range(col + 1, n):
                row[j] = (top[col] * row[j] - row[col] * top[j]) // previous
            row[col] = 0
        previous = top[col]
        rank += 1
        if rank == m:
            break
    return rank
