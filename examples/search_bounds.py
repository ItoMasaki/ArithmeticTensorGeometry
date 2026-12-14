"""Reproduce an exact value, an open interval and a better CP decomposition."""

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry import evaluate, search_bounds


def show(name, tensor, points, **options):
    result = search_bounds(tensor, points, **options)
    if not result.verify(tensor, points):
        raise AssertionError("local-map replay failed")
    print(f"{name:20}  [{evaluate(result.lower, 8)}, {evaluate(result.upper, 8)}]"
          f"  exact={result.is_exact}"
          f"  maps={result.lower_witness.method}, {result.upper_witness.method}")
    return result


def main():
    points = [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)]
    parity = np.array([[[1, 0], [0, 1]], [[0, 1], [1, 0]]])
    before = show("Parity, original", parity, points, basis_changes=False)
    after = show("Parity, basis search", parity, points)
    if (before.lower, before.upper) != (1, 3):
        raise AssertionError("unexpected original interval")
    if not after.is_exact or after.lower != sp.Rational(3, 2):
        raise AssertionError("the Hadamard maps should close the interval")

    w = np.array([[[0, 1], [1, 0]], [[1, 0], [0, 0]]])
    interval = show("W tensor", w, points)
    if interval.is_exact or interval.lower != 1:
        raise AssertionError("expected a nonzero interval")

    # The k-th slice is an outer product, even though every entry is nonzero.
    dense = np.array([[[(i + 1)**k * (j + 1)**k for k in range(3)]
                       for j in range(3)] for i in range(3)])
    seed = show("Dense, seed only", dense, points, budget=0)
    better = show("Dense, one trial", dense, points, budget=1, basis_changes=False)
    if (seed.upper_witness.size, better.upper_witness.size) != (9, 3):
        raise AssertionError("expected a reduction from nine terms to three")


if __name__ == "__main__":
    main()
