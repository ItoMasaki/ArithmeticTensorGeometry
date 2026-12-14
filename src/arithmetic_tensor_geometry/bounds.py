"""Finite bounds for a decomposition Y = Z + G + L in base two."""

from collections.abc import Iterable
from dataclasses import dataclass
from math import dist, fsum, isfinite, ldexp, log, log1p, log2, sqrt
from numbers import Real

from .geometry import diameter, half_perimeter
from .linear import _integers
from .product import SharedProduct, _integer


def _scaled_error_squared(target, z_scaled, g, b, q, max_entries) -> tuple[int, int]:
    """Validate integer data and return the numerator and denominator of epsilon**2."""
    y = target.dense(max_entries=max_entries)
    z, high = _integers(z_scaled), _integers(g)
    if z.shape != y.shape or high.shape != y.shape:
        raise ValueError("both arrays must match the grouped target shape")
    modulus = 1 << q
    if any(v % modulus for v in high.flat):
        raise ValueError("G must be divisible entrywise by 2**q")
    residual = (y.astype(object) - high) * (1 << b) - z
    squared = sum(x * x for x in residual.flat)
    total = target.nnz << (2 * b)
    if squared >= total:
        raise ValueError("relative Frobenius error must be less than one")
    return squared, total


@dataclass(frozen=True)
class TwoErrorBound:
    """Parameters for the paper's finite bounds.

    Y is the target. Entries of Z are multiples of 2**(-b), entries of G
    are multiples of 2**q, and epsilon bounds ||L||_F / ||Y||_F.
    Construction from scalars assumes these hypotheses. Use from_scaled
    to check the integer data and calculate the actual relative error.
    """

    target: SharedProduct
    b: int
    q: int
    epsilon: float

    def __post_init__(self):
        if not isinstance(self.target, SharedProduct):
            raise TypeError("target must be a SharedProduct")
        object.__setattr__(self, "b", _integer(self.b, "b", 0))
        object.__setattr__(self, "q", _integer(self.q, "q"))
        e = self.epsilon
        if isinstance(e, bool) or not isinstance(e, Real) or not 0 <= e < 1:
            raise ValueError("epsilon must be a real number in [0, 1)")
        if float(e) >= 1 or (e > 0 and float(e) == 0):
            raise ValueError("epsilon is too close to a boundary for float arithmetic")
        object.__setattr__(self, "epsilon", float(e))

    @classmethod
    def from_scaled(
        cls, target: SharedProduct, z_scaled, g, *, b: int, q: int,
        max_entries: int = 1_000_000,
    ) -> "TwoErrorBound":
        """Supply 2**b * Z and unscaled G as integer arrays in the basis of Y.

        No floating point operation is used before taking the relative norm.
        Python integers allow large G and Z to cancel exactly.
        """
        b, q = _integer(b, "b", 0), _integer(q, "q")
        squared, total = _scaled_error_squared(target, z_scaled, g, b, q, max_entries)
        # Scale by an even binary exponent to avoid underflow when squaring.
        shift = (total.bit_length() - squared.bit_length()) // 2 if squared else 0
        eps = ldexp(sqrt((squared << (2 * shift)) / total), -shift)
        if squared and not eps:
            raise ValueError("relative error is outside the supported floating-point range")
        return cls(target, b, q, eps)

    @property
    def alpha(self) -> float:
        return log1p(3 * self.epsilon) / log(2)

    @property
    def beta(self) -> float:
        return self.b / (self.b + self.q)

    def rank_lower_bound(self, left: Iterable[int]) -> float:
        """Lower bound for the flattening rank of Z, before integer rounding."""
        rank = self.target.cut_rank(left)
        if self.epsilon == 0 and self.b == 0:
            return rank
        retained = (1 - self.epsilon) * (1 + self.epsilon)
        penalty = log1p(self.epsilon / sqrt(retained)) / log(2)
        return max(0.0, retained * rank * ((self.q - penalty) / (self.q + self.b)))

    def spectral_lower_bound(self, *, refined: bool = True) -> float:
        """Lower bound for P_2(Z). The entropy version uses trial centers for chi."""
        a, b = self.alpha, self.beta
        theta = self.q / (self.b + self.q) - a
        if theta <= 0 or not isfinite(theta):
            raise ValueError("the spectral bound requires alpha + beta < 1")
        y = self.target
        w = y.cost()
        delta = half_perimeter(y.points)
        bits = [log2(d) for d in y.shape]
        if refined:
            # Any trial center gives an upper bound on the minimum gathering cost.
            centroid = tuple(fsum(t / len(y.points) for t in axis) for axis in zip(*y.points))
            radius_cost = min(
                fsum(weight * dist(p, o) for p, weight in zip(y.points, bits))
                for o in (*y.points, centroid)
            )
            excess = max(0.0, radius_cost - w)
            entropy = -fsum(p * log2(p) for p in (theta, a, b) if p > 0)
        else:
            # The introductory bound counts ALL entries, not just the nonzeros.
            excess = diameter(y.points) * fsum(bits)
            entropy = log2(3)
        return w - ((a + b) * excess + delta * entropy) / theta

    def wire_lower_bound(self, summands: int = 1) -> float:
        """Bound the largest wire cost if Z is a sum of this many restrictions."""
        m = _integer(summands, "summands")
        correction = half_perimeter(self.target.points) * log2(m)
        return max(0.0, self.spectral_lower_bound() - correction)
