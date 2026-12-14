"""Check the Python boundary of the Lean certificate exporter."""

from dataclasses import replace
from fractions import Fraction
import unittest

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry import lean_certificate, search_bounds


POINTS = [(0, 0), (1, 0), (0, 1), (1, 1)]


class LeanExportTests(unittest.TestCase):
    def test_exact_and_interval(self):
        identity = np.eye(2)
        bounds = search_bounds(identity, POINTS[:2])
        generated = lean_certificate(identity, POINTS[:2], bounds)
        self.assertEqual(lean_certificate(identity, POINTS[:2]), generated)
        self.assertIn("by decide +kernel", generated)
        self.assertIn("theorem exact_value", generated)
        w = [[[0, 1], [1, 0]], [[1, 0], [0, 0]]]
        interval = lean_certificate(w, POINTS[:3])
        self.assertIn("theorem bounds", interval)
        self.assertNotIn("theorem exact_value", interval)
        self.assertIn("upper := ⟨{0, 1, 2}, 3", interval)

    def test_different_dimensions_and_support(self):
        tensor = np.stack([np.eye(3), -7 * np.eye(3)], axis=1)
        text = lean_certificate(tensor, POINTS[:3])
        self.assertIn("shape := ![3, 2, 3]", text)
        self.assertIn("lower := ⟨{0, 2}, 3", text)
        self.assertIn("theorem exact_value", text)
        self.assertIn("Data 4 0", lean_certificate(np.ones((2,) * 4), POINTS))

    def test_rational_and_gaussian_entries(self):
        matrix = [[Fraction(1, 3), sp.I/2, 1], [0, 1, 1]]
        text = lean_certificate(matrix, POINTS[:2])
        self.assertIn("Data 2 (-1)", text)
        self.assertIn("⟨1/3, 0⟩", text)
        self.assertIn("⟨0, 1/2⟩", text)
        self.assertIn("hz : z^2 = -1", text)
        p, q = (0.1).as_integer_ratio()
        self.assertIn(f"⟨{p}/{q}, 0⟩", lean_certificate([0.1], POINTS[:1]))

    def test_stale_input_or_bound_is_rejected(self):
        bounds = search_bounds(np.eye(2), POINTS[:2])
        for data, sites, result in [
            (np.ones((2, 2)), POINTS[:2], bounds),
            (np.eye(2), [(0, 0), (3, 4)], bounds),
            (np.eye(2), POINTS[:2], replace(bounds, upper=5)),
            (np.eye(2), POINTS[:2], replace(bounds, lower_witness=None)),
        ]:
            with self.assertRaisesRegex(ValueError, "certify"):
                lean_certificate(data, sites, result)

    def test_unsupported_and_oversized(self):
        for data in (np.zeros((2, 2)), [[sp.sqrt(2)]], [["1"]]):
            with self.assertRaises(ValueError):
                lean_certificate(data, POINTS[:2])
        with self.assertRaisesRegex(ValueError, "max_entries"):
            lean_certificate(np.eye(3), POINTS[:2], max_entries=8)

    def test_method_metadata_is_not_executable_input(self):
        bounds = search_bounds(np.eye(2), POINTS[:2])
        tagged = replace(bounds, lower_witness=replace(
            bounds.lower_witness, method="untrusted\n#error arbitrary"))
        self.assertEqual(lean_certificate(np.eye(2), POINTS[:2], tagged),
                         lean_certificate(np.eye(2), POINTS[:2], bounds))
