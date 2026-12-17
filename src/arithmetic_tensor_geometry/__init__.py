"""Planar arithmetic tensor geometry and certified spectral bounds."""

from .bounds import TwoErrorBound
from .certificates import DiagonalWitness
from .codes import AbelianCode
from .dual import ExactFourSiteQuote, four_site_quote_exact, optimize_four_site_quote_exact
from .euclidean import EuclideanCutCell, EuclideanCutResult, euclidean_cut_test
from .exact import (
    ExactSharedProduct,
    convex_hull_exact,
    diameter_exact,
    evaluate,
    half_perimeter_exact,
)
from .exact_bounds import ExactTwoErrorBound
from .geometry import convex_hull, diameter, half_perimeter
from .gram import ExactFourSiteGram, four_cut_gram_exact, four_site_gram_exact
from .joint import JointCutResult, joint_cut_test
from .lean import lean_certificate, lean_error_certificate
from .linear import exact_rank, flatten, restrict
from .product import SharedIndex, SharedProduct
from .quad import ExactFourSiteBound, four_site_bound_exact
from .search import SpectralBounds, search_bounds

__all__ = [
    "DiagonalWitness", "SpectralBounds", "search_bounds", "lean_certificate", "lean_error_certificate",
    "SharedIndex", "SharedProduct", "TwoErrorBound",
    "ExactSharedProduct", "ExactTwoErrorBound", "AbelianCode", "evaluate",
    "convex_hull", "diameter", "half_perimeter",
    "convex_hull_exact", "diameter_exact", "half_perimeter_exact",
    "ExactFourSiteBound", "four_site_bound_exact",
    "ExactFourSiteGram", "four_site_gram_exact", "four_cut_gram_exact",
    "ExactFourSiteQuote", "four_site_quote_exact", "optimize_four_site_quote_exact",
    "JointCutResult", "joint_cut_test",
    "EuclideanCutCell", "EuclideanCutResult", "euclidean_cut_test",
    "exact_rank", "flatten", "restrict",
]
