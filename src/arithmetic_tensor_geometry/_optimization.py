"""Gradient search for diagonal restrictions, with a separate exact replay."""

from dataclasses import dataclass
from math import isfinite, prod, sqrt
from numbers import Real

import torch

from ._recovery import recover
from .certificates import DiagonalWitness, _array
from .product import SharedIndex, _integer
from .search import SpectralBounds, _best, _placement, search_bounds


@dataclass(frozen=True)
class MapFit:
    """Numerical maps and, only on exact replay, a rational certificate.

    Errors are relative Frobenius errors in the optimization dtype. The maps
    in the witness may differ by gauge, column order and exact correction.
    """

    maps: tuple[torch.Tensor, ...]
    initial_error: float
    relative_error: float
    witness: DiagonalWitness | None


@dataclass(frozen=True)
class OptimizedBounds:
    """The original interval, the refined interval and both numerical fits."""

    baseline: SpectralBounds
    bounds: SpectralBounds
    cp: MapFit
    local: MapFit


def _cp(factors):
    # Each factor has shape (restarts, dimension, rank). Leave the final
    # rank contraction to bmm, without materializing a dense diagonal.
    if len(factors) == 1:
        return factors[0].sum(-1)
    partial = factors[0]
    for factor in factors[1:-1]:
        partial = (partial.unsqueeze(2) * factor.unsqueeze(1)).flatten(1, 2)
    result = torch.bmm(partial, factors[-1].transpose(1, 2))
    return result.reshape(result.shape[0], *(f.shape[1] for f in factors))


def cp_reconstruct(factors) -> torch.Tensor:
    """Differentiable sum of column-wise outer products, without conjugation."""
    factors = tuple(factors)
    if not factors or any(f.ndim != 2 or not f.numel() for f in factors):
        raise ValueError("expected nonempty factor matrices")
    if any(f.shape[1] != factors[0].shape[1] for f in factors):
        raise ValueError("factor matrices must have the same number of columns")
    return _cp(tuple(f.unsqueeze(0) for f in factors))[0]


def _apply(source, maps):
    # The leading axis is the restart index. Rotate each processed axis to
    # the end so that the next contraction is always on axis 1.
    values = source.expand(maps[0].shape[0], *source.shape)
    for matrix in maps:
        tail = values.shape[2:]
        block = torch.bmm(matrix, values.reshape(*values.shape[:2], -1))
        values = block.reshape(*block.shape[:2], *tail).movedim(1, -1)
    return values


def _input(tensor, dtype, device, max_entries):
    if isinstance(tensor, torch.Tensor):
        if device is None:
            device = tensor.device
        if dtype is None and tensor.dtype in (
            torch.float32, torch.float64, torch.complex64, torch.complex128
        ):
            dtype = tensor.dtype
    # Capture the exact input *before* converting to the optimizer's dtype.
    array = _array(tensor, max_entries)
    if not array.any():
        raise ValueError("optimization requires a nonzero tensor")
    complex_input = any(x.is_real is not True for x in array.flat)
    if dtype is None:
        dtype = torch.complex128 if complex_input else torch.float64
    if dtype not in (torch.float32, torch.float64, torch.complex64, torch.complex128):
        raise TypeError("expected float32, float64, complex64 or complex128")
    if complex_input and not dtype.is_complex:
        raise ValueError("complex entries require a complex dtype")
    convert = complex if dtype.is_complex else float
    data = torch.tensor([convert(x) for x in array.flat], dtype=dtype, device=device)
    norm = torch.linalg.vector_norm(data)
    if not torch.isfinite(norm) or norm == 0:
        raise ValueError("input norm is not representable, rescale or change dtype")
    return array, data.reshape(array.shape), norm


@torch.enable_grad()
def _adam(forward, target, shapes, steps, restarts, lr, seed):
    # Independent starts share one batched graph. A private CPU generator
    # keeps the caller's random state untouched, including on accelerators.
    generator = torch.Generator(device="cpu").manual_seed(seed)
    params = []
    for rows, cols in shapes:
        m = torch.randn(restarts, rows, cols, generator=generator,
                        dtype=target.dtype, device="cpu") / sqrt(cols)
        params.append(m.to(target.device).requires_grad_())
    optimizer = torch.optim.Adam(params, lr=lr)
    best = [m.detach().clone() for m in params]
    errors = target.real.new_full((restarts,), float("inf"))
    denominator = target.abs().square().sum()
    for step in range(steps + 1):
        residual = forward(params) - target
        losses = residual.abs().square().flatten(1).sum(1) / denominator
        with torch.no_grad():
            if not step:
                initial = losses.clone()
            improved = losses < errors
            errors = torch.where(improved, losses, errors)
            for saved, m in zip(best, params):
                saved.copy_(torch.where(improved[:, None, None], m, saved))
        if step == steps:
            break
        optimizer.zero_grad(set_to_none=True)
        losses.sum().backward()
        optimizer.step()
    index = errors.argmin()
    if not torch.isfinite(errors[index]):
        raise ArithmeticError("no finite fit, rescale or change dtype")
    return tuple(m[index].clone() for m in best), initial.min().sqrt().item()


def _fit(inputs, size, support, *, lower, steps, restarts, lr, seed,
         max_denominator, max_entries):
    array, source, norm = inputs
    steps = _integer(steps, "steps")
    restarts = _integer(restarts, "restarts")
    seed = _integer(seed, "seed", 0)
    max_denominator = _integer(max_denominator, "max_denominator")
    if seed >= 2**64:
        raise ValueError("seed must fit an unsigned 64-bit integer")
    if not isinstance(lr, Real) or isinstance(lr, bool) or not isfinite(lr) or lr <= 0:
        raise ValueError("lr must be finite and positive")
    if support is None:
        support = range(array.ndim)
    label = SharedIndex(support, size)
    if label.sites[-1] >= array.ndim:
        raise ValueError("support refers to a nonexistent axis")
    size = label.dimension
    scaled = source / norm
    if lower:
        dims = tuple(size if i in label.sites else 1 for i in range(array.ndim))
        shapes = tuple(zip(dims, array.shape))
        if any(out > inp for out, inp in shapes):
            raise ValueError("diagonal size exceeds an active dimension")
        target = source.new_zeros(dims)
        k = torch.arange(size, device=source.device)
        target[tuple(k if i in label.sites else 0 for i in range(array.ndim))] = 1

        def forward(maps):
            return _apply(scaled, maps)
    else:
        shapes = tuple((d, size) for d in array.shape)
        target = scaled
        forward = _cp
    params = sum(m * n for m, n in shapes)
    intermediate = array.size if lower else max(array.size, prod(array.shape[:-1]) * size)
    if any(m * n > max_entries for m, n in shapes) or restarts * (params + intermediate) > 16_000_000:
        raise ValueError("optimization too large, reduce rank, tensor size or restarts")
    maps, initial = _adam(forward, target, shapes, steps, restarts, float(lr), seed)
    # Restore the physical scale once, on a single factor. Report the error
    # of the actual returned matrices after this change of scale.
    maps = (maps[0] / norm if lower else maps[0] * norm, *maps[1:])
    if lower:
        prediction = _apply(source, tuple(m[None] for m in maps))[0]
        error = torch.linalg.vector_norm(prediction - target) / sqrt(size)
    else:
        error = torch.linalg.vector_norm(cp_reconstruct(maps) - source) / norm
    if not torch.isfinite(error):
        raise ArithmeticError("nonfinite rescaled fit, change the optimization dtype")
    witness = recover(array, tuple(m.cpu().numpy() for m in maps), label.sites,
                      lower=lower, max_denominator=max_denominator)
    return MapFit(maps, initial, error.item(), witness)


def optimize_cp(tensor, rank, *, steps=300, restarts=8, lr=0.05, seed=0,
                max_denominator=16, max_entries=100_000, dtype=None, device=None) -> MapFit:
    """Fit rank outer products to T. An exact fit supplies an upper witness."""
    inputs = _input(tensor, dtype, device, max_entries)
    return _fit(inputs, rank, None, lower=False, steps=steps, restarts=restarts,
                lr=lr, seed=seed, max_denominator=max_denominator, max_entries=max_entries)


def optimize_local_maps(tensor, size, *, support=None, steps=300, restarts=8,
                        lr=0.05, seed=0, max_denominator=16, max_entries=100_000,
                        dtype=None, device=None) -> MapFit:
    """Fit local maps sending T to a shared diagonal, for a lower witness."""
    inputs = _input(tensor, dtype, device, max_entries)
    return _fit(inputs, size, support, lower=True, steps=steps, restarts=restarts,
                lr=lr, seed=seed, max_denominator=max_denominator, max_entries=max_entries)


def optimize_bounds(tensor, points, *, rank, size, support=None, budget=128,
                    basis_changes=True, steps=300, restarts=8, lr=0.05, seed=0,
                    max_denominator=16, max_entries=100_000, dtype=None,
                    device=None) -> OptimizedBounds:
    """Refine search_bounds using only validated improvements from each fit."""
    inputs = _input(tensor, dtype, device, max_entries)
    array = inputs[0]
    sites = _placement(points, array.ndim)
    baseline = search_bounds(array, sites, budget=budget, basis_changes=basis_changes,
                             max_entries=max_entries)
    options = dict(steps=steps, restarts=restarts, lr=lr, seed=seed,
                   max_denominator=max_denominator, max_entries=max_entries)
    cp = _fit(inputs, rank, None, lower=False, **options)
    local = _fit(inputs, size, support, lower=True, **options)
    lo = (baseline.lower, baseline.lower_witness, baseline.lower_checked)
    hi = (baseline.upper, baseline.upper_witness, baseline.upper_checked)
    if local.witness is not None:
        lo = _best(array, sites, [local.witness], lower=True, initial=lo)
    if cp.witness is not None:
        hi = _best(array, sites, [cp.witness], lower=False, initial=hi)
    refined = SpectralBounds(lo[0], hi[0], lo[1], hi[1], lo[2], hi[2])
    return OptimizedBounds(baseline, refined, cp, local)
