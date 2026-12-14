"""Reproduce exact costs and a dyadic error below double precision."""

import sympy as sp

from arithmetic_tensor_geometry import (
    AbelianCode, ExactSharedProduct, ExactTwoErrorBound,
    SharedIndex, evaluate, exact_rank, flatten,
)


def main():
    side = sp.Symbol("a", positive=True)
    triangle = ExactSharedProduct(
        [(0, 0), (side, 0), (side / 2, sp.sqrt(3) * side / 2)],
        [SharedIndex((0, 1, 2), 2)],
    )
    cost = triangle.cost_exact()
    if cost != 3 * side / 2 or cost != triangle.projected_cost_exact():
        raise AssertionError("the two symbolic triangle costs must coincide")
    print("Triangle, one shared bit:", cost)

    # Each pair of symbols determines x and y over Z/3Z.
    points = [(0, 0), (1, 0), (1, 1), (0, 1)]
    rows = [(1, 0, 1, 1), (0, 1, 1, -1)]
    code = AbelianCode(points, [3] * 4, rows)
    matrix = flatten(code.dense(), [0, 1])
    if exact_rank(matrix) != code.cut_rank([0, 1]) or code.nnz != 9:
        raise AssertionError("incorrect code cardinality or cut rank")
    exact = code.cost_exact()
    if sp.simplify(exact - 2 * sp.sqrt(2) * sp.log(3, 2)) != 0:
        raise AssertionError("unexpected symbolic code cost")
    print("Ternary square:", exact)
    print("80 significant digits:", evaluate(exact, 80))

    # Here 2**1200 * Z is integral. No floating-point conversion is necessary.
    wire = ExactSharedProduct(points[:2], [SharedIndex((0, 1), 2)])
    d = 1 << 1200
    bound = ExactTwoErrorBound.from_scaled(
        wire, [[d, -d * d], [-1, d]], [[0, d], [0, 0]], b=1200, q=1200
    )
    if bound.epsilon**2 != sp.Rational(1, 2 * d**2):
        raise AssertionError("the residual should be nonzero")
    print("Relative error:", evaluate(bound.epsilon, 40))
    print("Alpha:", evaluate(bound.alpha, 40))


if __name__ == "__main__":
    main()
