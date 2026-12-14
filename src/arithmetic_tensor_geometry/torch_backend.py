"""Optional PyTorch operations, decompositions and local-map optimization."""

from collections.abc import Iterable
from math import log2

import torch

from ._optimization import (
    MapFit,
    OptimizedBounds,
    cp_reconstruct,
    optimize_bounds,
    optimize_cp,
    optimize_local_maps,
)
from .geometry import convex_hull
from .product import SharedProduct

__all__ = [
    "MapFit", "OptimizedBounds", "cost", "cp_reconstruct", "dense", "optimize_bounds",
    "optimize_cp", "optimize_local_maps", "restrict",
]


def cost(model: SharedProduct, points: torch.Tensor) -> torch.Tensor:
    """Evaluate the model's cost at the supplied floating-point coordinates.

    Hull selection runs on a detached CPU copy. Edge lengths use the original
    tensor, so gradients are valid where the hull vertices remain unchanged.
    At collisions or changes of hull, the derivative need not be unique.
    """
    if points.shape != (len(model.points), 2):
        raise ValueError("expected one pair of coordinates per site")
    if not points.is_floating_point():
        raise TypeError("points must be a floating-point tensor")
    if not torch.isfinite(points).all():
        raise ValueError("coordinates must be finite")

    coordinates = [tuple(p) for p in points.detach().cpu().tolist()]
    # Keep a zero gradient even for products of singleton diagonals.
    result = points[0, 0] * 0.0
    for index in model.indices:
        if len(index.sites) == 1 or index.dimension == 1:
            continue
        site_at = {coordinates[i]: i for i in index.sites}
        hull = convex_hull(site_at)
        if len(hull) < 2:
            continue
        vertices = points[[site_at[p] for p in hull]]
        edges = vertices - vertices.roll(1, dims=0)
        # A two-vertex hull traverses the segment in both directions.
        lengths = torch.hypot(edges[:, 0], edges[:, 1])
        result = result + (lengths * 0.5).sum() * log2(index.dimension)
    return result


def dense(
    model: SharedProduct,
    *,
    dtype: torch.dtype | None = None,
    device: torch.device | str | None = None,
    max_entries: int = 1_000_000,
) -> torch.Tensor:
    """Materialize a small model, using PyTorch's default float unless specified."""
    return torch.as_tensor(
        model.dense(max_entries=max_entries),
        dtype=torch.get_default_dtype() if dtype is None else dtype,
        device=device,
    )


def restrict(tensor: torch.Tensor, maps: Iterable[torch.Tensor]) -> torch.Tensor:
    """Apply one (output, input) matrix per site, preserving the axis order.

    The matrices and tensor must have matching dtypes and devices.
    """
    maps = tuple(maps)
    if len(maps) != tensor.ndim:
        raise ValueError("expected one local map per axis")
    result = tensor
    for axis, matrix in enumerate(maps):
        if matrix.ndim != 2 or matrix.shape[1] != tensor.shape[axis]:
            raise ValueError(
                f"expected a matrix with {tensor.shape[axis]} columns at axis {axis}"
            )
        result = torch.tensordot(matrix, result, dims=([1], [axis])).movedim(0, axis)
    return result
