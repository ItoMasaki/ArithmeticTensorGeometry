"""Planar arithmetic tensor geometry for shared indices."""

from .bounds import TwoErrorBound
from .geometry import convex_hull, diameter, half_perimeter
from .linear import exact_rank, flatten, restrict
from .product import SharedIndex, SharedProduct

__all__ = [
    "SharedIndex", "SharedProduct", "TwoErrorBound",
    "convex_hull", "diameter", "half_perimeter",
    "exact_rank", "flatten", "restrict",
]
