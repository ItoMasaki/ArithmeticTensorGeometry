"""Outward integer bounds on base-two entropy and log sums of powers."""

from collections.abc import Iterable
from fractions import Fraction
from math import isqrt

from .product import _integer


def _log_units(n: int, d: int, bits: int) -> tuple[int, int]:
    """Lower bound and error for 2**bits * log2(n/d), with n >= d > 0."""
    k = n.bit_length() - d.bit_length()
    if n < d << k:
        k -= 1
    d <<= k
    if n == d:
        return k << bits, 0

    # Extract one digit per squaring. Every normalized mantissa is in
    # [1, 2), so each downward rounding loses at most 2 units in log2.
    # In the original log these errors have weights 1, 1/2, 1/4, ...
    # The unextracted tail costs at most one additional unit.
    mantissa = (n << bits) // d
    for _ in range(bits):
        square = (mantissa * mantissa) >> bits
        digit = int(square >= 2 << bits)
        mantissa = square >> digit
        k = 2 * k + digit
    return k, 5


def _power_units(gap: Fraction, bits: int) -> tuple[int, int]:
    """Lower bound and error for 2**(bits - gap), with gap >= 0."""
    if gap > bits:
        return 0, 1
    if gap.denominator == 1:
        return 1 << (bits - gap.numerator), 0

    # Round the gap up, then read its fractional bits from right to left.
    # Each bit j maps x to sqrt(x / 2**j). On [1/2, 1] the Lipschitz
    # constant is below 3/4, so the root truncations lose at most four
    # units in total. The input and final shift each cost at most one.
    unit = 1 << bits
    rounded = (gap.numerator * unit + gap.denominator - 1) // gap.denominator
    whole, digits = divmod(rounded, unit)
    value = unit
    for _ in range(bits):
        value = isqrt(value << (bits - (digits & 1)))
        digits >>= 1
    return value >> whole, 6


def log_mass_bounds(scores: Iterable[Fraction], precision: int) -> tuple[Fraction, Fraction]:
    """Enclose log2(sum(2**s for s in scores)) within 2**(-precision)."""
    values = tuple(map(Fraction, scores))
    if not values:
        raise ValueError("at least one score is required")
    peak = max(values)
    gaps = tuple(peak - s for s in values)
    # After removing the peak, the normalized sum is at least one.
    # Its log2 changes by at most twice the accumulated power errors.
    bits = _integer(precision, "precision", 0) + (5 + 12 * len(gaps)).bit_length()
    if all(g.denominator == 1 for g in gaps):
        # Preserve exact carries even for deep, complete binary codes.
        depth = max(gaps).numerator
        if bits < depth < len(gaps):
            mass = sum(1 << (depth - g.numerator) for g in gaps)
            if mass.bit_count() == 1:
                result = peak + mass.bit_length() - 1 - depth
                return result, result

    total = error = 0
    for gap in gaps:
        lower, extra = _power_units(gap, bits)
        total += lower
        error += extra
    unit = 1 << bits
    lower, extra = _log_units(total, unit, bits)
    return peak + Fraction(lower, unit), peak + Fraction(lower + extra + 2 * error, unit)


def entropy_bounds(probabilities: Iterable[Fraction], precision: int) -> tuple[Fraction, Fraction]:
    """Enclose base-two Shannon entropy within 2**(-precision)."""
    weights = tuple(map(Fraction, probabilities))
    if any(p < 0 for p in weights) or sum(weights) != 1:
        raise ValueError("probabilities must be nonnegative and sum to one")
    bits = _integer(precision, "precision", 0) + 3
    total = error = Fraction(0)
    for p in weights:
        if p:
            lower, extra = _log_units(p.denominator, p.numerator, bits)
            total += p * lower
            error += p * extra
    return total / (1 << bits), (total + error) / (1 << bits)
