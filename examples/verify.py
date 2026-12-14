"""Reproduce finite examples from the paper and an exact dyadic rank drop."""

from math import isclose, log2, sqrt

import numpy as np

from arithmetic_tensor_geometry import (
    SharedIndex,
    SharedProduct,
    TwoErrorBound,
    exact_rank,
    flatten,
    restrict,
)

TRIANGLE = ((0, 0), (1, 0), (0.5, sqrt(3) / 2))


def compare_cut_ranks():
    """Section 1: D(d) and the little Coppersmith-Winograd tensor."""
    d = 32
    y = SharedProduct(TRIANGLE, [SharedIndex(range(3), d)])
    # A summand is a wire on two sites, embedded into coordinates 1,...,d-1.
    # Its remaining site uses the fixed vector e_0.
    u = np.zeros(y.shape, dtype=np.int64)
    basis = np.eye(d, dtype=np.int64)
    costs = []
    for fixed in range(3):
        sites = [i for i in range(3) if i != fixed]
        wire = SharedProduct(TRIANGLE, [SharedIndex(sites, d - 1)])
        maps = [basis[:, :1] if i == fixed else basis[:, 1:] for i in range(3)]
        u += restrict(wire.dense(), maps)
        costs.append(wire.cost())

    def ranks(tensor):
        return tuple(exact_rank(flatten(tensor, [i])) for i in range(3))

    y_ranks, u_ranks = ranks(y.dense()), ranks(u)
    upper = max(costs) + 1.5 * log2(3)
    print(f"D({d}) ranks {y_ranks}, U ranks {u_ranks}")
    print(f"w(D) = {y.cost():.6f}, P(U) <= {upper:.6f}")
    if y_ranks != u_ranks or u_ranks != (d,) * 3 or upper >= y.cost():
        raise AssertionError("expected equal ranks and a strict geometric gap at d=32")


def rank_drop():
    # Z = [[1, -16], [-1/16, 1]]. Store 16*Z as integers.
    y = SharedProduct(TRIANGLE[:2], [SharedIndex((0, 1), 2)])
    z_scaled = [[16, -256], [-1, 16]]
    g = [[0, 16], [0, 0]]
    test = TwoErrorBound.from_scaled(y, z_scaled, g, b=4, q=4)
    lower = test.rank_lower_bound([0])
    rank = exact_rank(z_scaled)
    print(f"epsilon = {test.epsilon:.8f}, rank(Z) = {rank}, lower bound = {lower:.8f}")
    if rank != 1 or not 0 < lower <= rank or not isclose(test.epsilon, 1 / (16 * sqrt(2))):
        raise AssertionError("unexpected rank or two-error estimate")


def convergence():
    # Exact input, one summand. The introductory estimate has O(1/n) loss.
    y = SharedProduct(TRIANGLE, [SharedIndex(range(3), 2)])
    projected = y.projected_cost(2048)
    print(f"One shared bit: hull = {y.cost():.8f}, integrated cuts = {projected:.8f}")
    if not isclose(projected, y.cost(), abs_tol=1e-6):
        raise AssertionError("integrated cut ranks disagree with the hull")
    print("copies   introductory lower bound / copy    refined / copy")
    for n in (2, 8, 32, 128, 512):
        bound = TwoErrorBound(y.power(n), b=0, q=1, epsilon=0)
        intro = bound.spectral_lower_bound(refined=False) / n
        refined = bound.spectral_lower_bound() / n
        print(f"{n:>6}   {intro:>31.8f}    {refined:>14.8f}")
        if not (intro < refined and isclose(refined, 1.5)):
            raise AssertionError("unexpected per-copy bounds")


if __name__ == "__main__":
    compare_cut_ranks()
    rank_drop()
    convergence()
