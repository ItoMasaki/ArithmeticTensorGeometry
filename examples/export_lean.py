"""Print a fresh Lean certificate for the W tensor or a complex matrix."""

import argparse

import sympy as sp

from arithmetic_tensor_geometry import lean_certificate, search_bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--complex", action="store_true", help="use a 2×3 complex matrix")
    args = parser.parse_args()
    if args.complex:
        tensor = [[sp.Rational(1, 3), sp.I / 2, 1], [0, 1, 1]]
        points = [(0, 0), (3, 4)]
    else:
        tensor = [[[0, 1], [1, 0]], [[1, 0], [0, 0]]]
        points = [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)]
    result = search_bounds(tensor, points)
    print(lean_certificate(tensor, points, result), end="")


if __name__ == "__main__":
    main()
