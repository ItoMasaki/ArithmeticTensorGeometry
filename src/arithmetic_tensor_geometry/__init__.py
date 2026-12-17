"""Arithmetic tensor geometry and certified spectral bounds."""

from .asymmetric_target import AsymmetricTargetResult, asymmetric_target_test
from .bounds import TwoErrorBound
from .certificates import DiagonalWitness
from .codes import AbelianCode
from .diagonal_target import DiagonalTargetResult, diagonal_target_test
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
from .gram_target import GramTargetResult, gram_target_test
from .joint import JointCutResult, joint_cut_test
from .lean import lean_certificate, lean_error_certificate
from .linear import exact_rank, flatten, restrict
from .product import SharedIndex, SharedProduct
from .quad import ExactFourSiteBound, four_site_bound_exact
from .rate_obstruction import RateObstruction, rate_obstruction
from .search import SpectralBounds, search_bounds
from .supply_budget import (
    SupplyBudget,
    budget_capacities,
    minimal_excess_demands,
    normalize_supply,
)

__all__ = [
    "DiagonalWitness", "SpectralBounds", "search_bounds", "lean_certificate", "lean_error_certificate",
    "SharedIndex", "SharedProduct", "TwoErrorBound",
    "ExactSharedProduct", "ExactTwoErrorBound", "AbelianCode", "evaluate",
    "convex_hull", "diameter", "half_perimeter",
    "convex_hull_exact", "diameter_exact", "half_perimeter_exact",
    "ExactFourSiteBound", "four_site_bound_exact",
    "ExactFourSiteGram", "four_site_gram_exact", "four_cut_gram_exact",
    "ExactFourSiteQuote", "four_site_quote_exact", "optimize_four_site_quote_exact",
    "GramTargetResult", "gram_target_test", "DiagonalTargetResult", "diagonal_target_test",
    "AsymmetricTargetResult", "asymmetric_target_test",
    "SupplyBudget", "budget_capacities", "minimal_excess_demands", "normalize_supply",
    "RateObstruction", "rate_obstruction",
    "JointCutResult", "joint_cut_test",
    "EuclideanCutCell", "EuclideanCutResult", "euclidean_cut_test",
    "exact_rank", "flatten", "restrict",
]
