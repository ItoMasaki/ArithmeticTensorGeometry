import itertools
import unittest
from dataclasses import replace
from decimal import Decimal
from fractions import Fraction

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry import DiagonalWitness, search_bounds


TRIANGLE = ((0, 0), (1, 0), (sp.Rational(1, 2), sp.sqrt(3) / 2))
XOR = np.array([[[1, 0], [0, 1]], [[0, 1], [1, 0]]])
W = np.array([[[0, 1], [1, 0]], [[1, 0], [0, 0]]])


class SearchTests(unittest.TestCase):
    def test_xor_closes_after_hadamard(self):
        initial = search_bounds(XOR, TRIANGLE, basis_changes=False)
        self.assertEqual((initial.lower, initial.upper), (1, 3))
        result = search_bounds(XOR, TRIANGLE)
        self.assertEqual(result.lower, sp.Rational(3, 2))
        self.assertTrue(result.is_exact)
        self.assertEqual(result.gap, 0)
        self.assertTrue(result.verify(XOR, TRIANGLE))
        # Match both automatically discovered maps to lean/Parity.lean.
        h = sp.Matrix([[1, 1], [1, -1]])
        self.assertEqual(result.lower_witness.maps, (h / 4, h, h))
        self.assertEqual(result.upper_witness.maps, (2 * h, h / 2, h / 2))
        self.assertFalse(result.verify(W, TRIANGLE))
        self.assertFalse(result.verify(XOR, [(0, 0), (1, 0), (0, 1)]))
        self.assertFalse(replace(result, lower=0).verify(XOR, TRIANGLE))

    def test_general_tensor_can_leave_a_gap(self):
        result = search_bounds(W, TRIANGLE)
        self.assertFalse(result.is_exact)
        self.assertEqual(result.lower, 1)
        self.assertEqual(result.upper, 3 * sp.log(3, 2) / 2)
        self.assertGreater(result.gap, 0)
        self.assertTrue(result.verify(W, TRIANGLE))

    def test_explicit_witnesses_replayed_even_at_budget_zero(self):
        h = sp.Matrix([[1, 1], [1, -1]])
        lo = DiagonalWitness((0, 1, 2), 2, [h / 4, h, h])
        hi = DiagonalWitness((0, 1, 2), 2, [2 * h, h / 2, h / 2])
        result = search_bounds(XOR, TRIANGLE, budget=0, lower_witnesses=[lo], upper_witnesses=[hi])
        self.assertEqual(result.lower, sp.Rational(3, 2))
        self.assertTrue(result.is_exact)
        self.assertEqual(result.lower_witness, lo)
        self.assertEqual(result.upper_witness, hi)
        self.assertTrue(lo.certifies_lower(XOR))
        self.assertTrue(hi.certifies_upper(XOR))
        self.assertFalse(hi.certifies_lower(XOR))
        self.assertFalse(lo.certifies_upper(XOR))
        with self.assertRaisesRegex(ValueError, "invalid lower"):
            search_bounds(XOR, TRIANGLE, budget=0, lower_witnesses=[hi])
        with self.assertRaisesRegex(ValueError, "invalid upper"):
            search_bounds(XOR, TRIANGLE, upper_witnesses=[lo])

    def test_reject_nonzero_off_diagonals_without_tolerance(self):
        unscaled = DiagonalWitness((0, 1, 2), 2, [sp.eye(2)] * 3)
        tensor = np.zeros_like(XOR, dtype=object)
        tensor[0, 0, 0] = tensor[1, 1, 1] = 1
        self.assertTrue(unscaled.certifies_lower(tensor))
        tensor[0, 1, 0] = Fraction(1, 10**300)
        self.assertFalse(unscaled.certifies_lower(tensor))
        self.assertFalse(unscaled.certifies_upper(tensor))
        self.assertFalse(unscaled.certifies_lower(np.ones_like(XOR)))

    def test_proportional_spectator(self):
        # The far spectator does not enlarge the support of the shared label.
        tensor = np.stack([np.eye(3), -7 * np.eye(3)], axis=1)
        sites = [(0, 0), (99, 18), (3, 4)]
        result = search_bounds(tensor, sites)
        self.assertTrue(result.verify(tensor, sites))
        self.assertEqual(result.upper_witness.support, (0, 2))
        self.assertEqual(result.lower, 5 * sp.log(3, 2))
        self.assertTrue(result.is_exact)

    def test_search_improves_upper(self):
        t = np.array([[[(i + 1)**k * (j + 1)**k for k in range(3)]
                       for j in range(3)] for i in range(3)])
        seed = search_bounds(t, TRIANGLE, budget=0)
        improved = search_bounds(t, TRIANGLE, budget=1, basis_changes=False)
        self.assertEqual((seed.upper_witness.size, improved.upper_witness.size), (9, 3))
        self.assertTrue(improved.verify(t, TRIANGLE))

    def test_rational_and_complex_inputs(self):
        for matrix in (
            [[Decimal("0.1"), Fraction(1, 3)], [0, 1]],
            [[1 + 1j, -sp.I], [sp.I, 2]],
            [[1, 1], [1, 1 + 1 / sp.Integer(10)**100]],
            [[0.125, 1.0], [0, np.nextafter(0.0, 1.0)]],
        ):
            points = TRIANGLE[:2]
            result = search_bounds(matrix, points)
            self.assertEqual((result.lower, result.upper), (1, 1))
            self.assertTrue(result.verify(matrix, points))

    def test_single_axis_simple_and_zero(self):
        for tensor, sites in (([2, -4], TRIANGLE[:1]), (np.ones_like(XOR), TRIANGLE)):
            result = search_bounds(tensor, sites)
            self.assertEqual((result.lower, result.upper), (0, 0))
            self.assertTrue(result.verify(tensor, sites))
        zero = search_bounds(np.zeros_like(XOR), TRIANGLE)
        self.assertEqual(zero.lower, -sp.oo)
        self.assertEqual(zero.gap, 0)
        self.assertTrue(zero.verify(np.zeros_like(XOR), TRIANGLE))
        self.assertFalse(zero.verify(XOR, TRIANGLE))

    def test_invalid_inputs(self):
        for tensor in ([], 5, [True], [sp.sqrt(2)], ["2"], [np.inf], [np.nan], [sp.Symbol("x")]):
            with self.subTest(tensor=tensor), self.assertRaises(ValueError):
                search_bounds(tensor, TRIANGLE[:1])
        with self.assertRaises(ValueError):
            search_bounds(XOR, TRIANGLE[:2])
        with self.assertRaises(ValueError):
            search_bounds(XOR, TRIANGLE, budget=-1)
        with self.assertRaises(ValueError):
            search_bounds(XOR, TRIANGLE, max_entries=7)
        with self.assertRaises(ValueError):
            DiagonalWitness((0, 0), 2, [sp.eye(2)] * 2)
        with self.assertRaises(ValueError):
            DiagonalWitness((0,), 2, [[["1"]]])

    def test_every_binary_two_by_two_by_two_tensor(self):
        for entries in itertools.product((0, 1), repeat=8):
            tensor = np.array(entries).reshape(2, 2, 2)
            result = search_bounds(tensor, TRIANGLE, budget=12, basis_changes=False)
            self.assertTrue(result.verify(tensor, TRIANGLE))
            self.assertLessEqual(result.lower, result.upper)
