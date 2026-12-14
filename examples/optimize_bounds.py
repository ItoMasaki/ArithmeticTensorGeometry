"""Compare numerical residuals and exact certificates for two small tensors."""

import sympy as sp
import torch

from arithmetic_tensor_geometry import torch_backend as tb


def report(name, tensor):
    points = [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)]
    result = tb.optimize_bounds(tensor, points, rank=2, size=2, seed=0)
    print(name)
    for label, fit in (("CP", result.cp), ("Local", result.local)):
        print(f"  {label} relative error {fit.initial_error:.3g} -> {fit.relative_error:.3g}")
        print("  Exact maps:", fit.witness.maps if fit.witness else "none recovered")
    print(f"  Before [{result.baseline.lower}, {result.baseline.upper}]")
    print(f"  After  [{result.bounds.lower}, {result.bounds.upper}]")
    if not result.bounds.verify(tensor, points):
        raise AssertionError("failed independent replay")
    return result.bounds


def main():
    data = torch.ones((2, 2, 2), dtype=torch.float64)
    data[0, 0, 0] = 0
    exact = report("All ones except 000", data)
    if not exact.is_exact or exact.lower != sp.Rational(3, 2):
        raise AssertionError("expected the value proved in lean/Optimized.lean")

    w = torch.zeros_like(data)
    w[0, 0, 1] = w[0, 1, 0] = w[1, 0, 0] = 1
    interval = report("W tensor", w)
    if interval.is_exact:
        raise AssertionError("the rank-two proposals should leave an open gap")


if __name__ == "__main__":
    main()
