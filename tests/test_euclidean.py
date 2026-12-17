"""Public four-site Euclidean certificates and replay."""

import unittest
from fractions import Fraction

from arithmetic_tensor_geometry import EuclideanCutResult, euclidean_cut_test, joint_cut_test


EDGES = ((0, 2), (1, 3), (0, 1), (2, 3), (0, 3), (1, 2))
DEMAND = list(zip(EDGES, (9, 512, 0, 0, 0, 0)))
SUPPLY = list(zip(EDGES, (0, 0, 1034, 1034, 1034, 1034)))


class EuclideanCutTests(unittest.TestCase):
    def check_result(self, result, status, branches, subdivisions=2):
        self.assertIsInstance(result, EuclideanCutResult)
        self.assertEqual(result.status, status)
        self.assertEqual(len(result.cells), 3 * subdivisions)
        self.assertEqual(result.margin_lower, min(c.margin_lower for c in result.cells))
        self.assertEqual(result.margin_lower >= 0, status == "certified")
        for i, cell in enumerate(result.cells):
            order, j = divmod(i, subdivisions)
            self.assertEqual(cell.order, order)
            self.assertEqual(cell.left, Fraction(j, subdivisions))
            self.assertEqual(cell.right, Fraction(j + 1, subdivisions))
            for x in (cell.left, cell.right, cell.margin_lower):
                self.assertIsInstance(x, Fraction)
            self.assertEqual(len(cell.probabilities), branches)
            self.assertTrue(all(isinstance(p, Fraction) and p >= 0 for p in cell.probabilities))
            self.assertEqual(sum(cell.probabilities), 1)

    def test_clifford_square_and_replay(self):
        self.assertEqual(joint_cut_test(DEMAND, SUPPLY, 1).status, "violated")
        coarse = euclidean_cut_test(DEMAND, SUPPLY, 1, subdivisions=1)
        self.check_result(coarse, "undecided", 6, 1)
        result = euclidean_cut_test(iter(DEMAND), iter(SUPPLY), 1)
        self.check_result(result, "certified", 6)
        self.assertGreater(result.margin_lower, 4)
        witnesses = tuple(c.probabilities for c in result.cells)
        replay = euclidean_cut_test(DEMAND, SUPPLY, 1, probabilities=witnesses, max_steps=0)
        self.assertEqual(replay, result)

    def test_two_exact_branch_distributions(self):
        # GeoRegionClifford.biased_rows, permuted into EDGES order.
        a, b = Fraction(59, 240), Fraction(61, 240)
        first, second = (0, 0, a, a, b, b), (0, 0, b, b, a, a)
        witnesses = (first, first, first, second, second, first)
        result = euclidean_cut_test(DEMAND, SUPPLY, 1, probabilities=witnesses)
        self.assertGreater(result.margin_lower, 4)
        wrong = euclidean_cut_test(DEMAND, SUPPLY, 1, probabilities=(first,) * 6)
        self.check_result(wrong, "undecided", 6)

    def test_refine_with_same_witnesses(self):
        # A midpoint split preserves the old endpoints and raises
        # the intervening chord for this grid.
        coarse = euclidean_cut_test(DEMAND, SUPPLY, 1)
        witnesses = [c.probabilities for c in coarse.cells for _ in range(2)]
        fine = euclidean_cut_test(DEMAND, SUPPLY, 1, subdivisions=4, probabilities=witnesses)
        for i, cell in enumerate(fine.cells):
            self.assertGreaterEqual(cell.margin_lower, coarse.cells[i // 2].margin_lower)

    def test_inherits_unrestricted_margin(self):
        d = list(zip(EDGES, (8, 8, 1, 1, 1, 1)))
        s = [(edge, 21) for edge in EDGES]
        base = joint_cut_test(d, s, 1)
        result = euclidean_cut_test(d, s, 1)
        self.assertGreaterEqual(result.margin_lower, base.margin_lower)

    def test_zero_labels_and_branch_multiplicity(self):
        empty = euclidean_cut_test([], [((), 0)], subdivisions=3)
        self.check_result(empty, "certified", 1, 3)
        self.assertEqual(empty.margin_lower, 0)
        result = euclidean_cut_test([((2,), 99), (range(4), 2)], [((), 0)] * 2, 1)
        self.check_result(result, "certified", 2)
        self.assertEqual(result.margin_lower, 0)

    def test_exact_large_signed_margins(self):
        bits = 1 << 2048
        for delta, status in ((-1, "undecided"), (3, "certified")):
            result = euclidean_cut_test([(range(4), bits)], [(range(4), bits + delta)])
            self.check_result(result, status, 1)
            self.assertEqual(result.margin_lower, delta)
        wide = euclidean_cut_test([(range(4), bits)], [(range(4), bits), ((), 0)], 1)
        self.check_result(wide, "certified", 2)
        self.assertEqual(wide.margin_lower, 1)

    def test_invalid_inputs(self):
        for name in ("subdivisions", "selector_bits", "max_steps", "precision"):
            for value in (-1, True, 0.5):
                with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                    euclidean_cut_test([], [((), 0)], **{name: value})
        with self.assertRaises(ValueError):
            euclidean_cut_test([], [((), 0)], subdivisions=0)
        for bad in ([], [((0, 0), 1)], [((4,), 0)], [((), -1)]):
            with self.subTest(supply=bad), self.assertRaises(ValueError):
                euclidean_cut_test([], bad)

    def test_invalid_witnesses(self):
        valid = ((1, 0),) * 6
        for ps in (valid[:5], valid + valid, ((1,),) * 6, ((1.0, 0),) * 6,
                   ((2, -1),) * 6, valid[:5] + ((0, 0),)):
            with self.subTest(probabilities=ps), self.assertRaises(ValueError):
                euclidean_cut_test([], [((), 0)] * 2, probabilities=ps)
