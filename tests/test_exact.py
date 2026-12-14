import random
import unittest
from decimal import Decimal
from fractions import Fraction

import numpy as np
import sympy as sp

from arithmetic_tensor_geometry import (
    AbelianCode, ExactSharedProduct, SharedIndex, SharedProduct,
    convex_hull_exact, diameter_exact, evaluate, exact_rank, half_perimeter_exact,
)


class ExactGeometryTests(unittest.TestCase):
    def test_extreme_precision_and_degeneracy(self):
        x = 10**100
        gap = Fraction(1, 10**100)
        points = [(x, 0), (x + gap, 0), (x + gap, gap), (x, gap), (x, gap)]
        self.assertEqual(len(convex_hull_exact(points)), 4)
        self.assertEqual(half_perimeter_exact(points), 2 * gap)
        self.assertEqual(diameter_exact(points), sp.sqrt(2) * gap)
        self.assertEqual(half_perimeter_exact(points[:2]), gap)
        self.assertEqual(half_perimeter_exact(points[:1]), 0)
        self.assertEqual(diameter_exact(points[:1]), 0)

    def test_symbolic_length(self):
        a = sp.Symbol("a", positive=True)
        model = ExactSharedProduct(
            [(0, 0), (a, 0), (a / 2, sp.sqrt(3) * a / 2)],
            [SharedIndex(range(3), 2)],
        )
        self.assertEqual(model.cost_exact(), 3 * a / 2)
        self.assertEqual(model.projected_cost_exact(), 3 * a / 2)
        self.assertEqual(model.power(512).cost_exact(), 768 * a)
        self.assertEqual(sp.diff(model.cost_exact(), a), sp.Rational(3, 2))
        with self.assertRaises(ValueError):
            model.cost()
        with self.assertRaises(ValueError):
            ExactSharedProduct([(0, 0), (sp.Symbol("b", real=True), 0)], [])

    def test_input_conversion(self):
        points = [(np.int64(0), Decimal("0.1")), (Fraction(1, 3), 0.1)]
        model = ExactSharedProduct(points, [])
        self.assertEqual(model.points[0][1], sp.Rational(1, 10))
        self.assertEqual(model.points[1], (sp.Rational(1, 3), sp.Rational(0.1)))
        self.assertEqual(model.cost_exact(), 0)
        self.assertEqual(exact_rank(sp.eye(3)), 3)

    def test_arbitrary_precision(self):
        y = ExactSharedProduct([(0, 0), (1, 1)], [SharedIndex((0, 1), 3)])
        w = sp.sqrt(2) * sp.log(3) / sp.log(2)
        self.assertEqual(y.cost_exact(), w)
        self.assertLess(abs(y.cost(220) - sp.N(w, 240)), sp.Rational(1, 10**218))
        tiny = sp.Rational(1, 2**1800)
        ratio = evaluate(sp.log(1 + tiny), 100) / tiny
        self.assertLess(abs(ratio - 1), sp.Rational(1, 10**98))
        for invalid in (0, 1.5, False, -2):
            with self.assertRaises(ValueError):
                evaluate(w, invalid)

    def test_invalid_placements(self):
        for bad in ([], [(0, 0), (0, 0)], [(Decimal("NaN"), 0)], [(sp.oo, 0)],
                    [(sp.I, 0)], [(1,)], [("1/2", 0)], [(True, 0)], [(np.inf, 0)]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                ExactSharedProduct(bad, [])
        for bad in (sp.oo, sp.nan, sp.I, "sqrt(3)", Decimal("Infinity")):
            with self.assertRaises(ValueError):
                evaluate(bad)

    def test_grouped_basis_and_code_embedding(self):
        points = [(0, 0), (1, 1), (0, 1), (1, 0)]
        indices = [SharedIndex([2, 1], 2), SharedIndex([0, 1], 3), SharedIndex([0], 2)]
        model = ExactSharedProduct(points, indices[:1]) * ExactSharedProduct(points, indices[1:])
        for product in (model, SharedProduct(points, indices), model.power(0)):
            code = AbelianCode.from_shared_product(product)
            np.testing.assert_array_equal(code.dense(), product.dense())
            self.assertEqual(code.cut_rank([0]), product.cut_rank([0]))
        cost = AbelianCode.from_shared_product(model).cost_exact()
        self.assertEqual(sp.simplify(cost - model.cost_exact()), 0)
        self.assertEqual(model.power(0).cost_exact(), 0)

    def test_independent_formulas_for_seeded_products(self):
        rng = random.Random(2718)
        grid = [(x, y) for x in range(-2, 3) for y in range(-2, 3)]
        for n in range(2, 7):
            points = rng.sample(grid, n)
            indices = [
                SharedIndex(rng.sample(range(n), rng.randrange(1, n + 1)), 2**i)
                for i in range(1, 5)
            ]
            model = ExactSharedProduct(points, indices)
            symbolic = model.cost_exact()
            self.assertEqual(sp.simplify(model.projected_cost_exact() - symbolic), 0)
            self.assertAlmostEqual(float(symbolic), SharedProduct(points, indices).cost())
