"""Exact four-site quotes with a separate diagonal correction per supply branch."""

from collections.abc import Iterable
from dataclasses import dataclass
from functools import cache

import sympy as sp

from .exact import _points, exact_number, half_perimeter_exact, log2_exact, sign
from .product import _integer
from .quad import _sites, four_site_bound_exact

_Menu = Iterable[tuple[Iterable[int], int]]


@dataclass(frozen=True)
class ExactFourSiteQuote:
    """Two upper bounds on the demand price under modular comparison.

    The share applies to the first diagonal, with the remainder on the
    second. Diagonals use original site indices. The lightest balanced
    cut has weight trimmed_mass. Both adjusted_scale and gap refer to
    the geometry after removing this cut. At positive original scale,
    mass_ratio is 2**((upper_bound - supply) / scale). A ratio at most
    one certifies the unpenalized supply bound.
    """

    diagonals: tuple[tuple[int, int], tuple[int, int]]
    loads: tuple[sp.Rational, sp.Rational]
    share: sp.Expr
    scale: sp.Expr
    trimmed_mass: sp.Expr
    adjusted_scale: sp.Expr
    gap: sp.Expr
    demand: sp.Expr
    supply: sp.Expr
    adjusted_supply: sp.Expr
    upper_bound: sp.Expr
    previous_bound: sp.Expr
    mass_ratio: sp.Expr
    optimal_interval: tuple[sp.Rational, sp.Rational] | None = None


def _mass(prices: Iterable[sp.Expr], scale: sp.Expr) -> tuple[sp.Expr, bool]:
    exponents = tuple(price / scale for price in prices)
    # Keep very large integer powers symbolic, including repeated summands.
    eager = all(not isinstance(e, sp.Rational) or abs(e) <= 4096 for e in exponents)
    terms = (sp.Pow(2, e, evaluate=eager) for e in exponents)
    return sp.Add(*terms, evaluate=eager), eager


def _choose_share(scale, gap, loads, branches, steps):
    """Bracket a minimizer of the sum of exponentials of affine functions."""
    zero, one = sp.S.Zero, sp.S.One
    if sign(scale) == 0 or sign(gap) == 0:
        return sp.S.Half, (sp.S.Half, sp.S.Half)
    left, right = loads
    lines = [(w + gap * (right - v), gap * (left - right - u + v))
             for w, u, v in branches]

    def slope(z):
        # The omitted factor log(2)/scale is positive.
        value = sp.S.Zero
        for base, rate in lines:
            if rate != 0:
                term, _ = _mass([(base + rate * z)], scale)
                value += rate * term
        return sign(value)

    def mass(z):
        return _mass((base + rate * z for base, rate in lines), scale)[0]

    if slope(zero) >= 0:
        return zero, (zero, zero)
    if slope(one) <= 0:
        return one, (one, one)
    lo, hi = zero, one
    for _ in range(steps):
        mid = (lo + hi) / 2
        direction = slope(mid)
        if direction == 0:
            return mid, (mid, mid)
        if direction < 0:
            lo = mid
        else:
            hi = mid
    return (lo if sign(mass(lo) - mass(hi)) <= 0 else hi), (lo, hi)


def optimize_four_site_quote_exact(
    points, demands: _Menu, supplies: _Menu, selector_bits: int = 0, *, steps: int = 8,
) -> ExactFourSiteQuote:
    """Bound the best split by bisection on the sign of the mass derivative.

    The returned optimal_interval contains a minimizing share. Its width is
    at most 2**(-steps). Equal endpoints certify an exact optimum. Otherwise
    the quote uses the better of the two endpoints. If SymPy cannot resolve
    a required sign, use four_site_quote_exact with an explicit share.
    """
    return _quote(points, demands, supplies, selector_bits, None, _integer(steps, "steps", 0))


def four_site_quote_exact(
    points, demands: _Menu, supplies: _Menu, selector_bits: int = 0, *, share=sp.S.Half,
) -> ExactFourSiteQuote:
    """Price demand and supply menus on any four planar sites.

    Entries are (site indices, nonnegative integer bits). Supply branches
    retain their multiplicities, including zero-bit branches. Each diagonal
    carries all bits of its own pair and half those of containing triples.
    Remove the lightest balanced cut from the scale and all supports
    meeting both diagonals. Deduct each branch's weighted diagonal charge
    before the base-two log sum at the adjusted scale. The upper bound adds
    back both demand charges. The previous bound uses the crossing penalty
    when the removed cut has zero weight and the tree factor otherwise.
    The comparison hypothesis itself is left to the caller.
    """
    return _quote(points, demands, supplies, selector_bits, exact_number(share), None)


def _quote(points, demands, supplies, selector_bits, share, steps):
    points = _points(points)
    bound = four_site_bound_exact(points)
    selector_bits = _integer(selector_bits, "selector_bits", 0)
    if steps is None and (sign(share) < 0 or sign(1 - share) < 0):
        raise ValueError("share must lie in [0, 1]")

    i0, i1, i2, i3 = bound.order
    diagonals = ((i0, i3), (i1, i2))
    scale = bound.scale
    trimmed_mass = bound.balanced_weights[2]
    adjusted_scale = scale - trimmed_mass
    _, B, C = bound.opposite_sums
    gap = C - B + 2 * trimmed_mass

    @cache
    def width(sites):
        if len(sites) < 2:
            return sp.S.Zero
        return half_perimeter_exact(points[i] for i in sites)

    def branch(sites, bits):
        support = _sites(sites)
        bits = _integer(bits, "bits", 0)
        charge = sp.Rational(bits * (4 - len(support)), 2)
        crosses = all(not support.isdisjoint(pair) for pair in diagonals)
        return (bits * width(support), bits if crosses else 0,
                charge if support.issuperset(diagonals[0]) else sp.S.Zero,
                charge if support.issuperset(diagonals[1]) else sp.S.Zero)

    demand = left = right = sp.S.Zero
    crossing_bits = 0
    for sites, bits in demands:
        price, crossing, u, v = branch(sites, bits)
        demand += price
        crossing_bits += crossing
        left += u
        right += v
    loads = (left, right)
    prices, branches = [], []
    for sites, bits in supplies:
        price, crossing, u, v = branch(sites, bits)
        prices.append(price)
        branches.append((price - trimmed_mass * crossing, u, v))
    if not prices:
        raise ValueError("supplies must contain at least one branch")

    interval = None
    if steps is not None:
        share, interval = _choose_share(adjusted_scale, gap, loads, branches, steps)

    def penalty(u, v):
        return gap * (share * u + (1 - share) * v)

    correction = trimmed_mass * crossing_bits + penalty(*loads)
    adjusted = [w - penalty(u, v) for w, u, v in branches]

    def quote(values, unit, mass=None):
        if sign(unit) == 0:
            return sp.S.Zero
        if len(set(values)) == 1:
            return values[0] + unit * (selector_bits + log2_exact(len(values)))
        if mass is None:
            mass, _ = _mass(values, unit)
        return unit * (selector_bits + log2_exact(mass))

    adjusted_supply = quote(adjusted, adjusted_scale)
    upper_bound = adjusted_supply + correction
    trimmed = sign(trimmed_mass) != 0
    if sign(scale) == 0:
        supply = sp.S.Zero
        mass_ratio = sp.S.One
    elif trimmed or len(prices) == 1:
        supply = quote(prices, scale)
        mass_ratio, _ = _mass([upper_bound - supply], scale)
    else:
        # Equal scales allow direct comparison of the exponential sums.
        mass, eager = _mass(prices, scale)
        shifted, shifted_eager = _mass((w + correction for w in adjusted), scale)
        supply = quote(prices, scale, mass)
        if shifted == mass:
            mass_ratio = sp.S.One
        elif eager and shifted_eager:
            mass_ratio = shifted / mass
        else:
            # Ordinary division can expand a deferred power when mass is rational.
            mass_ratio = sp.Mul(shifted, sp.Pow(mass, -1, evaluate=False), evaluate=False)

    previous_bound = bound.factor * supply if trimmed else supply + gap * min(loads)
    return ExactFourSiteQuote(
        diagonals, loads, share, scale, trimmed_mass, adjusted_scale, gap, demand,
        supply, adjusted_supply, upper_bound, previous_bound, mass_ratio, interval,
    )
