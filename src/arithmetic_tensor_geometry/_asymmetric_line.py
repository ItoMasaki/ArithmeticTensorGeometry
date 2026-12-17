"""Optimal splits of the two side paths when only diagonal 02 is demanded."""

from fractions import Fraction

from ._joint_bounds import _log_units, _power_units


def _split(left: int, right: int, bits: int) -> tuple[Fraction, bool]:
    """Minimize 2**(left*t) + 2**(right*(1-t)) on the unit interval."""
    if left == right:
        return Fraction(1, 2), True
    small, large = sorted((left, right))
    # Compare the endpoint derivatives without building a huge power.
    if small < large.bit_length() and small << small <= large:
        return Fraction(int(left < right)), True

    # At an interior minimum the two derivatives cancel. The solution
    # is rational exactly when the capacity ratio is a power of two.
    lower, error = _log_units(large, small, bits + 2)
    log_ratio = Fraction(2 * lower + error, 1 << (bits + 3))
    if left > right:
        log_ratio = -log_ratio
    t = (right + log_ratio) / (left + right)
    return min(Fraction(1), max(Fraction(0), t)), error == 0


def line_candidate(
    d: tuple[int, ...], a: int, bits: int
) -> tuple[Fraction, Fraction, bool]:
    """Place labels (0,1,2,3) at (0,x,1,y) for side order 01,03,12,23.

    True certifies a global optimum. For each path the minimum leg slope
    applies to all positive legs at its split. Both path lengths are at
    least the normalized demand distance u and their sum is at least 2.
    Their common slope contribution cannot decrease, so the tangent price
    drops by at most (1-u) times the absolute slope difference over mass.
    """
    x, x_exact = _split(d[0], d[2], bits)
    y, y_exact = _split(d[1], d[3], bits)
    if not (x_exact and y_exact):
        return x, y, False

    # Divide every exponential by the largest one, including both idle
    # branches. Enclose both slopes and bound total mass from below.
    scores = tuple(c*t for c, t in zip(d, (x, y, 1-x, 1-y))) + (0, 0)
    peak = max(scores)
    places = bits + max(d).bit_length() + 4
    powers = tuple(_power_units(peak - score, places) for score in scores)
    lower = tuple(c*lo for c, (lo, _) in zip(d, powers))
    upper = tuple(c*(lo + error) for c, (lo, error) in zip(d, powers))
    difference = max(min(upper[0], upper[2]) - min(lower[1], lower[3]),
                     min(upper[1], upper[3]) - min(lower[0], lower[2]))
    mass = sum(lo for lo, _ in powers)
    return x, y, difference <= a * mass
