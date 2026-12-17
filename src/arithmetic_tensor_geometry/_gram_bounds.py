"""Outward-rounded Gaussian widths for four sites with rational squared distances."""

from math import isqrt

import sympy as sp


def _ceil(n: int, d: int) -> int:
    return -(-n // d)


def _sqrt(x: sp.Rational, q: int) -> tuple[int, int]:
    """Enclose q times sqrt(x) between consecutive integers."""
    n = int(x.p) * q**2
    d = int(x.q)
    lo = isqrt(n // d)
    return lo, lo + (lo * lo * d != n)


def _atan(lo: int, hi: int, q: int) -> tuple[int, int]:
    """Enclose q atan(x) for 0 <= lo/q <= x <= hi/q <= 1/2."""
    # u and v enclose q*x**k. Round each term outward before adding it.
    u, v = lo, hi
    lo2, hi2, q2 = lo**2, hi**2, q**2
    a = b = 0
    k = 1
    while u:
        if k % 4 == 1:
            a += u // k
            b += _ceil(v, k)
        else:
            a -= _ceil(v, k)
            b -= u // k
        u = u * lo2 // q2
        v = _ceil(v * hi2, q2)
        k += 2
    # The alternating remainder is bounded by the first omitted term.
    error = _ceil(v, k)
    return max(0, a - error), b + error


def _pi(q: int) -> tuple[int, int]:
    """Machin's identity for q times pi."""
    a, b = _atan(q // 5, _ceil(q, 5), q)
    c, d = _atan(q // 239, _ceil(q, 239), q)
    return 16 * a - 4 * d, 16 * b - 4 * c


def _angle(n: sp.Rational, m: sp.Rational, q: int,
           pi: tuple[int, int]) -> tuple[int, int]:
    """Enclose q acos(n / sqrt(m)) without subtracting rounded squares."""
    cos2 = sp.Rational(n**2, m)
    sin2 = 1 - cos2
    # Reflect to beta in [0, pi/4]. The half-angle tangent is at most
    # sqrt(2)-1. Form sin² before taking roots, even near a flat face.
    s, t = _sqrt(min(sin2, cos2), q)
    c, d = _sqrt(max(sin2, cos2), q)
    a, b = _atan(q * s // (q + d), _ceil(q * t, q + c), q)
    lo, hi = 2 * a, 2 * b
    if sin2 > cos2:
        lo, hi = pi[0] // 2 - hi, _ceil(pi[1], 2) - lo
    if n < 0:
        lo, hi = pi[0] - hi, pi[1] - lo
    return max(0, lo), hi


def half_perimeter_bounds(
    squares: tuple[sp.Rational, ...], bits: int
) -> tuple[sp.Rational, sp.Rational]:
    """Bound the half-sum of at most four edge lengths, counting repeats."""
    q = 1 << (bits + 1)
    lower, upper = zip(*(_sqrt(x, q) for x in squares))
    return sp.Rational(sum(lower), 2*q), sp.Rational(sum(upper), 2*q)


def tetrahedron_bounds(
    terms: tuple[tuple[sp.Rational, sp.Rational, sp.Rational], ...], bits: int
) -> tuple[sp.Rational, sp.Rational]:
    """Enclose sum sqrt(L) acos(N/sqrt(M)) / (2 pi) to absolute span 2**-bits.

    The caller supplies the six rational triples with L > 0 and N² < M.
    """
    # Budget additional places for long edges and for accumulated term rounding.
    size = max(int(l2.p).bit_length() - int(l2.q).bit_length() for l2, _, _ in terms)
    places = bits + max(0, (size + 2) // 2) + 16
    places += places.bit_length()
    while True:
        q = 1 << places
        pi = _pi(q)
        lower = upper = 0
        for l2, n, m in terms:
            a, b = _sqrt(l2, q)
            c, d = _angle(n, m, q, pi)
            lower += a * c
            upper += b * d
        lo = sp.Rational(lower, 2 * q * pi[1])
        hi = sp.Rational(upper, 2 * q * pi[0])
        if hi - lo <= sp.Rational(1, 1 << bits):
            return lo, hi
        places *= 2
