"""Independent checks on outward bounds used by the joint cut test."""

import unittest
from decimal import Decimal, localcontext
from fractions import Fraction

from arithmetic_tensor_geometry._joint_bounds import entropy_bounds, log_mass_bounds


def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


class JointBoundsTests(unittest.TestCase):
    def check_enclosure(self, bounds, expected, precision):
        lo, hi = bounds
        self.assertIsInstance(lo, Fraction)
        self.assertIsInstance(hi, Fraction)
        self.assertLessEqual(lo, expected)
        self.assertLessEqual(expected, hi)
        self.assertLessEqual(hi - lo, Fraction(1, 1 << precision))

    def test_exact_powers_and_common_shift(self):
        shift = Fraction(-17, 13)
        for scores, value in (([shift], shift), ([shift] * 8, shift + 3),
                              ([shift, shift - 1, shift - 1], shift + 1)):
            self.assertEqual(log_mass_bounds(iter(scores), 64), (value, value))

    def test_deep_exact_binary_code(self):
        # The last two terms carry through every preceding binary digit.
        scores = list(range(-1, -201, -1)) + [-200]
        self.assertEqual(log_mass_bounds(scores, 16), (0, 0))
        probs = [Fraction(1, 1 << -s) for s in scores]
        expected = sum(-p * s for p, s in zip(probs, scores))
        self.assertEqual(entropy_bounds(probs, 16), (expected, expected))

    def test_exact_entropy_with_zeros(self):
        self.assertEqual(entropy_bounds([0, 1, 0], 0), (0, 0))
        weights = [Fraction(1, 2), Fraction(1, 4), 0, Fraction(1, 4)]
        self.assertEqual(entropy_bounds(iter(weights), 64), (Fraction(3, 2),) * 2)

    def test_signed_scores_against_decimal(self):
        with localcontext() as ctx:
            ctx.prec = 110
            log_two = Decimal(2).ln()
            for scores in ([Fraction(-7, 3), Fraction(1, 13), 0, Fraction(5, 7)],
                           [Fraction(-2, 9), -1, -2, -300], [0] * 23):
                mass = sum((decimal(x) * log_two).exp() for x in scores)
                reference = Fraction(mass.ln() / log_two)
                for bits in (0, 8, 64, 160):
                    with self.subTest(scores=scores, bits=bits):
                        self.check_enclosure(log_mass_bounds(scores, bits), reference, bits)

    def test_entropy_against_decimal(self):
        with localcontext() as ctx:
            ctx.prec = 110
            weights = [Fraction(n, 101) for n in (3, 29, 0, 1, 68)]
            reference = -sum(decimal(p) * decimal(p).ln() for p in weights if p)
            expected = Fraction(reference / Decimal(2).ln())
            for bits in (0, 16, 64, 160):
                with self.subTest(bits=bits):
                    self.check_enclosure(entropy_bounds(weights, bits), expected, bits)

    def test_large_offsets_and_tiny_positive_tail(self):
        scores = [Fraction(-2, 7), 1, Fraction(5, 3)]
        bounds = log_mass_bounds(scores, 64)
        for offset in (10**12, -(10**12)):
            shifted = log_mass_bounds([s + offset for s in scores], 64)
            self.assertEqual(shifted, tuple(x + offset for x in bounds))
        # A term too small to retain cannot justify an exact zero log sum.
        lo, hi = log_mass_bounds([0, -(10**12)], 80)
        self.assertLessEqual(lo, 0)
        self.assertGreater(hi, 0)
        self.assertLessEqual(hi - lo, Fraction(1, 1 << 80))

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            log_mass_bounds([], 64)
        for weights in ([], [0], [Fraction(1, 2)], [2, -1]):
            with self.subTest(weights=weights), self.assertRaises(ValueError):
                entropy_bounds(weights, 64)
        for func in (log_mass_bounds, entropy_bounds):
            for bits in (-1, 0.5, True):
                with self.subTest(func=func.__name__, bits=bits), self.assertRaises(ValueError):
                    func([1], bits)
