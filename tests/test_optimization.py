"""End-to-end checks of optimization and rational recovery."""

import unittest

import numpy as np
import sympy as sp

try:
    import torch
except ModuleNotFoundError as exc:
    if exc.name != "torch":
        raise
    raise unittest.SkipTest("optional dependency torch is missing") from exc

from arithmetic_tensor_geometry import torch_backend as tb


TRIANGLE = [(0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2)]
TARGET = np.array([0] + [1] * 7).reshape(2, 2, 2)


class OptimizationTests(unittest.TestCase):
    def test_matches_lean_optimized(self):
        result = tb.optimize_bounds(TARGET, TRIANGLE, rank=2, size=2)
        self.assertEqual(result.baseline.lower, 1)
        self.assertEqual(result.baseline.upper, 3 * sp.log(3, 2) / 2)
        for fit in (result.local, result.cp):
            self.assertLess(fit.relative_error, fit.initial_error)
            self.assertLess(fit.relative_error, 0.01)
        # Same matrices as lean/Optimized.lean, including the order of terms.
        signed = sp.Matrix([[-1, 1], [0, 1]])
        up = sp.Matrix([[1, 1], [0, 1]])
        down = sp.Matrix([[1, -1], [0, 1]])
        self.assertEqual(result.cp.witness.maps, (signed, up, up))
        self.assertEqual(result.local.witness.maps, (signed, down, down))
        self.assertTrue(result.cp.witness.certifies_upper(TARGET))
        self.assertTrue(result.local.witness.certifies_lower(TARGET))
        self.assertTrue(result.bounds.verify(TARGET, TRIANGLE))
        self.assertEqual(result.bounds.lower, sp.Rational(3, 2))
        self.assertTrue(result.bounds.is_exact)

    def test_unattainable_rank_does_not_discard_lower_improvement(self):
        result = tb.optimize_bounds(TARGET, TRIANGLE, rank=1, size=2)
        self.assertIsNone(result.cp.witness)
        self.assertEqual(result.bounds.lower, sp.Rational(3, 2))
        self.assertEqual(result.bounds.upper_witness, result.baseline.upper_witness)
        self.assertTrue(result.bounds.verify(TARGET, TRIANGLE))

    def test_weaker_extraction_does_not_discard_upper_improvement(self):
        result = tb.optimize_bounds(TARGET, TRIANGLE, rank=2, size=1)
        self.assertEqual(result.bounds.upper, sp.Rational(3, 2))
        self.assertEqual(result.bounds.lower_witness, result.baseline.lower_witness)
        self.assertTrue(result.bounds.verify(TARGET, TRIANGLE))

    def test_extract_on_partial_support(self):
        source = torch.stack((torch.eye(2), torch.zeros(2, 2))).requires_grad_()
        result = tb.optimize_bounds(source, TRIANGLE, rank=2, size=2, support=(1, 2),
                                    budget=0, seed=0)
        self.assertTrue(result.bounds.verify(source, TRIANGLE))
        self.assertEqual(result.bounds.lower, 1)
        self.assertEqual(result.bounds.lower_witness.support, (1, 2))
        self.assertEqual(result.bounds.upper_witness, result.baseline.upper_witness)
        self.assertTrue(result.bounds.is_exact)

    def test_multiple_axes_and_complex_gauge(self):
        data = np.array([1, -1j])[:, None, None, None] * np.ones((2, 2, 2, 2))
        fit = tb.optimize_cp(data, rank=1)
        self.assertTrue(fit.witness.certifies_upper(data))
        self.assertEqual(fit.maps[0].dtype, torch.complex128)
        self.assertEqual(tuple(tb.cp_reconstruct(fit.maps).shape), data.shape)

    def test_invalid_numeric_domain(self):
        with self.assertRaises(ValueError):
            tb.optimize_cp([[0, 0]], rank=1)
        with self.assertRaises(ValueError):
            tb.optimize_cp([[1j]], rank=1, dtype=torch.float32)
        with self.assertRaises(TypeError):
            tb.optimize_cp([[1, 2]], rank=1, dtype=torch.int32)
        with self.assertRaises(ValueError):
            tb.optimize_local_maps(TARGET, size=3)
        with self.assertRaises(ValueError):
            tb.optimize_cp(TARGET, rank=10**6)
