"""Planar arithmetic tensor geometry for shared indices and abelian codes."""

from .bounds import TwoErrorBound
from .codes import AbelianCode
from .exact import (
    ExactSharedProduct,
    convex_hull_exact,
    diameter_exact,
    evaluate,
    half_perimeter_exact,
)
from .exact_bounds import ExactTwoErrorBound
from .geometry import convex_hull, diameter, half_perimeter
from .linear import exact_rank, flatten, restrict
from .product import SharedIndex, SharedProduct

__all__ = [
    "SharedIndex", "SharedProduct", "TwoErrorBound",
    "ExactSharedProduct", "ExactTwoErrorBound", "AbelianCode", "evaluate",
    "convex_hull", "diameter", "half_perimeter",
    "convex_hull_exact", "diameter_exact", "half_perimeter_exact",
    "exact_rank", "flatten", "restrict",
]
