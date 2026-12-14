"""Symbolic finite bounds for products of shared indices, in base two."""

from collections.abc import Iterable
from dataclasses import dataclass

import sympy as sp

from .bounds import _scaled_error_squared
from .exact import (
    ExactSharedProduct,
    diameter_exact,
    distance,
    exact_number,
    half_perimeter_exact,
    log2_exact,
    sign,
)
from .product import _integer


def _nonnegative(value: sp.Expr) -> sp.Expr:
    # Eager Max may choose the wrong branch after low-precision cancellation.
    if isinstance(value, sp.Rational):
        return max(sp.S.Zero, value)
    return sp.Max(0, value, evaluate=False)


@dataclass(frozen=True)
class ExactTwoErrorBound:
    """Exact expressions for the bounds on Z in Y = Z + G + L.

    Supply an exact relative norm bound epsilon, or derive it from integer
    arrays with from_scaled. Use evaluate(expr, digits) for decimal values.
    """

    target: ExactSharedProduct
    b: int
    q: int
    epsilon: sp.Expr

    def __post_init__(self):
        if not isinstance(self.target, ExactSharedProduct):
            raise TypeError("target must be an ExactSharedProduct")
        object.__setattr__(self, "b", _integer(self.b, "b", 0))
        object.__setattr__(self, "q", _integer(self.q, "q"))
        e = exact_number(self.epsilon)
        direction = sign(e)
        if direction < 0 or sign(1 - e) <= 0:
            raise ValueError("epsilon must be a real number in [0, 1)")
        object.__setattr__(self, "epsilon", e if direction else sp.S.Zero)

    @classmethod
    def from_scaled(
        cls, target: ExactSharedProduct, z_scaled, g, *, b: int, q: int,
        max_entries: int = 1_000_000,
    ) -> "ExactTwoErrorBound":
        """Check 2**b * Z and unscaled G, retaining the exact relative norm."""
        b, q = _integer(b, "b", 0), _integer(q, "q")
        num, den = _scaled_error_squared(target, z_scaled, g, b, q, max_entries)
        return cls(target, b, q, sp.sqrt(sp.Rational(num, den)))

    @property
    def alpha(self) -> sp.Expr:
        return log2_exact(1 + 3 * self.epsilon)

    @property
    def beta(self) -> sp.Rational:
        return sp.Rational(self.b, self.b + self.q)

    def rank_lower_bound(self, left: Iterable[int]) -> sp.Expr:
        """Return the nonnegative lower bound before integer rounding."""
        rank = self.target.cut_rank(left)
        retained = 1 - self.epsilon**2
        penalty = log2_exact(1 + self.epsilon / sp.sqrt(retained))
        return _nonnegative(retained * rank * (self.q - penalty) / (self.q + self.b))

    def spectral_lower_bound(self, *, refined: bool = True) -> sp.Expr:
        """Bound P_2(Z) with the entropy or introductory estimate."""
        # Compare before taking logarithms, including at the strict boundary.
        beta = self.beta
        theta = 1 - beta
        if self.epsilon != 0:
            margin = 2**theta - 1 - 3 * self.epsilon
            if sign(margin) <= 0:
                raise ValueError("the spectral bound requires alpha + beta < 1")
            # theta = log2(s / r) with s = 2**(1-beta), r = 1+3*epsilon.
            # Use the exact identity log(s/r) = 2 atanh((s-r)/(s+r))
            # so a small positive margin survives low-precision comparisons.
            theta = 2 * sp.atanh(margin / (2**theta + 1 + 3 * self.epsilon)) / sp.log(2)
        alpha = self.alpha
        y = self.target
        w = y.cost_exact()
        if refined and self.epsilon == 0 and beta == 0:
            return w
        delta = half_perimeter_exact(y.points)
        bits = [log2_exact(d) for d in y.shape]
        if refined:
            # Every trial center gives an upper bound on the gathering cost.
            center = tuple(sum(axis) / len(y.points) for axis in zip(*y.points))
            costs = [
                sum(weight * distance(p, o) for p, weight in zip(y.points, bits))
                for o in (*y.points, center)
            ]
            excess = sp.Max(0, sp.Min(*costs) - w)
            entropy = -sum(p * log2_exact(p) for p in (theta, alpha, beta) if p != 0)
        else:
            excess = diameter_exact(y.points) * sum(bits)
            entropy = log2_exact(3)
        return w - ((alpha + beta) * excess + delta * entropy) / theta

    def wire_lower_bound(self, summands: int = 1) -> sp.Expr:
        """Bound the largest cost among the given number of wire restrictions."""
        m = _integer(summands, "summands")
        correction = half_perimeter_exact(self.target.points) * log2_exact(m)
        return _nonnegative(self.spectral_lower_bound() - correction)
