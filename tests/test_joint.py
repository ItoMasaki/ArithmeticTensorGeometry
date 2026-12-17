"""Seven simultaneous cut inequalities and their numerical certificates."""

import unittest
from decimal import Decimal, localcontext
from fractions import Fraction

from arithmetic_tensor_geometry import JointCutResult, joint_cut_test


EDGES = ((0, 2), (1, 3), (0, 1), (2, 3), (0, 3), (1, 2))
DEMAND = list(zip(EDGES, (8, 8, 1, 1, 1, 1)))
SUPPLY = [(s, 21) for s in EDGES]
WITNESS = (Fraction(1, 4),) * 2 + (Fraction(1, 8),) * 4


class JointCutTests(unittest.TestCase):
    def check_result(self, result, status, branches):
        self.assertIsInstance(result, JointCutResult)
        self.assertEqual(result.status, status)
        for simplex, n in ((result.probabilities, branches), (result.cut_weights, 7)):
            self.assertEqual(len(simplex), n)
            self.assertTrue(all(isinstance(x, Fraction) and x >= 0 for x in simplex))
            self.assertEqual(sum(simplex), 1)
        self.assertEqual(len(result.row_lower), 7)
        self.assertTrue(all(isinstance(x, Fraction) for x in result.row_lower))
        self.assertIsInstance(result.margin_upper, Fraction)
        self.assertIsInstance(result.margin_lower, Fraction)
        self.assertEqual(result.margin_lower, min(result.row_lower))
        self.assertLessEqual(result.margin_lower, result.margin_upper)
        if status == "certified":
            self.assertGreaterEqual(result.margin_lower, 0)
        elif status == "violated":
            self.assertLess(result.margin_upper, 0)
        else:
            self.assertLess(result.margin_lower, 0)
            self.assertGreaterEqual(result.margin_upper, 0)

    def test_six_pair_witness(self):
        # The two diagonals get half the probability in total. H(p) = 5/2.
        r = joint_cut_test(iter(DEMAND), iter(SUPPLY), 1, probabilities=WITNESS)
        self.check_result(r, "certified", 6)
        self.assertEqual(r.probabilities, WITNESS)
        self.assertEqual(r.row_lower, (4, 4, 4, 4, Fraction(5, 4), 10, Fraction(5, 4)))
        self.assertEqual(r.margin_lower, Fraction(5, 4))

    def test_sharp_margin(self):
        # GeoJointSharp.sharp_margin. Round a dual optimizer to rationals
        # before independently bounding its log mass.
        with localcontext() as ctx:
            ctx.prec = 90
            slope = (Decimal(32) / 5).ln() / Decimal(2).ln()
            target = (Decimal(84) / 5).ln() / Decimal(2).ln() - 16 * slope / 21 + Decimal("1.5")
            d = Fraction(slope / 21).limit_denominator(10**12)
        q = ((1 - 2 * d) / 4,) * 4 + (d, 0, d)
        p = (Fraction(8, 21),) * 2 + (Fraction(5, 84),) * 4
        r = joint_cut_test(DEMAND, SUPPLY, 1, probabilities=p, cut_weights=q, precision=96)
        self.check_result(r, "certified", 6)
        self.assertLessEqual(r.margin_lower, target)
        self.assertLessEqual(target, r.margin_upper)
        self.assertLess(r.margin_upper - r.margin_lower, Fraction(1, 2**95))

    def test_uniform_inconclusive_then_search(self):
        p = (Fraction(1, 6),) * 6
        q = (Fraction(1, 7),) * 7
        manual = joint_cut_test(DEMAND, SUPPLY, 1, probabilities=p, cut_weights=q)
        self.check_result(manual, "undecided", 6)
        self.assertEqual(manual.iterations, 0)
        self.assertEqual((manual.probabilities, manual.cut_weights), (p, q))
        self.assertLess(manual.row_lower[4], 0)
        self.assertEqual(joint_cut_test(DEMAND, SUPPLY, 1, max_steps=0), manual)
        found = joint_cut_test(DEMAND, SUPPLY, 1)
        self.check_result(found, "certified", 6)
        self.assertLessEqual(found.iterations, 256)
        replay = joint_cut_test(DEMAND, SUPPLY, 1, probabilities=found.probabilities,
                                cut_weights=found.cut_weights)
        self.assertEqual(replay.row_lower, found.row_lower)
        self.assertEqual(replay.margin_upper, found.margin_upper)

    def test_clifford_square(self):
        demand = list(zip(EDGES, (9, 512, 0, 0, 0, 0)))
        supply = list(zip(EDGES, (0, 0, 1034, 1034, 1034, 1034)))
        half = Fraction(1, 2)
        q = (0, 0, 0, 0, half, 0, half)
        r = joint_cut_test(demand, supply, 1, cut_weights=q, precision=93)
        self.check_result(r, "violated", 6)
        self.assertEqual(r.cut_weights, q)
        # At unit scale the mass is 1/2 + 2**(-519).
        self.assertGreater(r.margin_upper, -1)
        self.assertLessEqual(r.margin_upper, -1 + Fraction(1, 2**93))
        self.check_result(joint_cut_test(demand, supply, 1), "violated", 6)

    def test_triple_support_and_tiny_negative_price(self):
        eps = Fraction(1, 2**90)
        q = (1 - eps, 0, eps, 0, 0, 0, 0)
        r = joint_cut_test([((0, 1, 2), 1)], [((0, 1), 1)], cut_weights=q)
        self.check_result(r, "violated", 1)
        self.assertEqual(r.row_lower, (0, 0, -1, 0, -1, 0, 0))
        self.assertEqual(r.margin_upper, -eps)

    def test_scores_outside_float_range(self):
        bits = 1 << 2048
        r = joint_cut_test([(range(4), bits + 1)], [(range(4), bits), ((), 0)])
        self.check_result(r, "violated", 2)
        self.assertEqual(r.iterations, 0)
        self.assertEqual(r.margin_lower, -1)
        self.assertGreater(r.margin_upper, -1)
        self.assertLessEqual(r.margin_upper, -1 + Fraction(1, 2**64))

    def test_zero_width_labels_and_repeated_branches(self):
        # A pair of identical zero-bit branches pays one bit of entropy.
        p = (Fraction(1, 2),) * 2
        r = joint_cut_test([((), 9), ((1,), 8), (range(4), 2)],
                           [((), 0), ((), 0)], 1, probabilities=p)
        self.check_result(r, "certified", 2)
        self.assertEqual(r.row_lower, (0,) * 7)
        self.assertEqual(r.margin_upper, 0)
        empty = joint_cut_test([], [((3,), 99)])
        self.check_result(empty, "certified", 1)
        self.assertEqual((empty.margin_lower, empty.margin_upper), (0, 0))

    def test_invalid_menus(self):
        with self.assertRaises(ValueError):
            joint_cut_test([], [])
        for bad in (((0, 0), 1), ((0, 4), 2), ((True,), 2), ((1,), -1), ((), 0.5)):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    joint_cut_test([bad], SUPPLY)
                with self.assertRaises(ValueError):
                    joint_cut_test(DEMAND, [bad])
        for name in ("selector_bits", "max_steps", "precision"):
            for value in (-1, 0.5, True):
                with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                    joint_cut_test(DEMAND, SUPPLY, **{name: value})

    def test_invalid_simplexes(self):
        for name, n in (("probabilities", 6), ("cut_weights", 7)):
            for vector in ([1], [0] * n, [-1, 2] + [0] * (n - 2), [1.0] + [0] * (n - 1)):
                with self.subTest(name=name, vector=vector), self.assertRaises(ValueError):
                    joint_cut_test(DEMAND, SUPPLY, **{name: vector})
