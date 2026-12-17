"""Exact Gram factorization with a negative quadratic form witness."""

import sympy as sp

from .exact import sign


def gram_factor(
    gram: sp.ImmutableMatrix,
) -> tuple[sp.ImmutableMatrix | None, tuple[sp.Expr, ...] | None]:
    """For symmetric G, return a minimal C with G = C Cᵀ or v with vᵀ G v < 0."""
    n = gram.rows
    factor = sp.ImmutableMatrix.zeros(n, 0)
    basis = sp.ImmutableMatrix.eye(n)
    residual = gram
    # Throughout elimination, residual = G - C Cᵀ = basisᵀ G basis.
    # The second identity lifts a failing direction to the original basis.
    for i in range(n):
        pivot = residual[i, i]
        direction = basis[:, i]
        s = sign(pivot)
        if s < 0:
            return None, tuple(direction)
        if s == 0:
            for j in range(i + 1, n):
                if sign(residual[i, j]):
                    # The quadratic form at e_j + t e_i is exactly -1.
                    t = -(residual[j, j] + 1) / (2 * residual[i, j])
                    return None, tuple((basis[:, j] + t * direction).applyfunc(sp.simplify))
            continue

        col = residual[:, i]
        factor = factor.row_join((col / sp.sqrt(pivot)).applyfunc(sp.simplify))
        basis = (basis - direction * col.T / pivot).applyfunc(sp.simplify)
        residual = (residual - col * col.T / pivot).applyfunc(sp.simplify)
    return factor, None
