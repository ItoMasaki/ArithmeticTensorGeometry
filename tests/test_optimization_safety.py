"""Independent checks on numerical proposals and exact certification."""

import unittest
from math import nextafter

import numpy as np

try:
    import torch
except ModuleNotFoundError as exc:
    if exc.name != "torch":
        raise
    raise unittest.SkipTest("optional dependency torch is missing") from exc

from arithmetic_tensor_geometry import search_bounds, torch_backend as tb


class OptimizationSafetyTests(unittest.TestCase):
    def test_complex_cp_coefficients_and_gradients(self):
        # Rectangular, non-contiguous factors. CP uses products without conjugation.
        factors = []
        for n in (2, 3, 4):
            x = torch.arange(2 * n, dtype=torch.float64).view(2, n) / 10
            factors.append(torch.complex(x, 1 - x).T.requires_grad_())
        expected = torch.einsum("ir,jr,kr->ijk", *factors)
        torch.testing.assert_close(tb.cp_reconstruct(factors), expected)
        self.assertTrue(torch.autograd.gradcheck(lambda *f: tb.cp_reconstruct(f), tuple(factors)))

    def test_fits_preserve_rng_and_caller_gradients(self):
        source = torch.tensor([[1., -2.], [0., 1.]], requires_grad=True)
        source.grad = torch.ones_like(source)
        original = source.detach().clone()
        state = torch.get_rng_state().clone()
        for optimize in (tb.optimize_cp, tb.optimize_local_maps):
            with self.subTest(optimize=optimize.__name__):
                options = dict(steps=3, restarts=2, seed=45)
                first = optimize(source, 2, **options)
                second = optimize(source, 2, **options)
                torch.testing.assert_close(first.maps, second.maps)
                self.assertTrue(torch.equal(torch.get_rng_state(), state))
                torch.testing.assert_close(source, original)
                torch.testing.assert_close(source.grad, torch.ones_like(source))

    def test_complex_errors_match_reconstruction(self):
        data = torch.tensor([[[1j, 1], [2, 0], [0, -1j]],
                             [[1, 0], [-1j, 1j], [0, 1]]], dtype=torch.complex128)
        options = dict(steps=4, restarts=2, dtype=torch.complex128)
        cp = tb.optimize_cp(data, 2, **options)
        local = tb.optimize_local_maps(data, 2, support=(0, 2), **options)
        reconstructed = torch.einsum("ir,jr,kr->ijk", *cp.maps)
        extracted = torch.einsum("abc,ia,jb,kc->ijk", data, *local.maps)
        diagonal = torch.eye(2, dtype=data.dtype).reshape(2, 1, 2)
        self.assertEqual(extracted.shape, diagonal.shape)
        for fit, actual, target in ((cp, reconstructed, data), (local, extracted, diagonal)):
            expected = torch.linalg.vector_norm(actual - target) / torch.linalg.vector_norm(target)
            self.assertAlmostEqual(fit.relative_error, expected.item(), places=9)

    def test_rounding_cannot_create_a_rank_one_certificate(self):
        # The determinant is positive, but the entire float32 matrix is ones.
        data = torch.tensor([[1, 1], [1, nextafter(1, 2)]], dtype=torch.float64)
        self.assertGreater(data[1, 1].item(), 1)
        self.assertTrue((data.float() == 1).all())
        fit = tb.optimize_cp(data, 1, steps=100, restarts=2, dtype=torch.float32)
        self.assertIsNone(fit.witness)

    def test_failed_proposals_preserve_an_open_interval(self):
        # Mode ranks (1, 2, 2) rule out both a one-term CP decomposition
        # and extraction of a size-two diagonal on all three sites.
        data = np.stack([np.eye(2), np.zeros((2, 2))])
        sites = [(0, 0), (1, 0), (0, 1)]
        initial = search_bounds(data, sites, budget=0)
        self.assertFalse(initial.is_exact)
        result = tb.optimize_bounds(data, sites, rank=1, size=2, budget=0,
                                    steps=4, restarts=1)
        self.assertIsNone(result.cp.witness)
        self.assertIsNone(result.local.witness)
        self.assertEqual(result.baseline, initial)
        self.assertEqual((result.bounds.lower, result.bounds.upper), (initial.lower, initial.upper))
        self.assertTrue(result.bounds.verify(data, sites))

    def test_invalid_fit_parameters(self):
        data = [[1, 0], [0, 1]]
        for optimize in (tb.optimize_cp, tb.optimize_local_maps):
            for opts in (dict(steps=-1), dict(restarts=0), dict(lr=0),
                         dict(lr=float("nan")), dict(max_denominator=0),
                         dict(max_entries=3)):
                with self.subTest(optimize=optimize.__name__, opts=opts):
                    with self.assertRaises(ValueError):
                        optimize(data, 2, **opts)
            with self.assertRaises(ValueError):
                optimize(data, 0)
            with self.assertRaises(ValueError):
                optimize([[1, np.inf], [0, 1]], 2)
        for support in ((), (0, 0), (0, 2)):
            with self.assertRaises(ValueError):
                tb.optimize_local_maps(data, 2, support=support)
