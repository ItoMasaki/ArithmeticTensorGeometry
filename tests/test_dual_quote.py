"""Exact diagonal charges on both sides of a four-site comparison."""

import unittest

import sympy as sp

from arithmetic_tensor_geometry import (
    ExactFourSiteQuote,
    four_site_bound_exact,
    four_site_quote_exact,
    optimize_four_site_quote_exact,
)


RECT = ((0, 0), (3, 0), (3, 4), (0, 4))
INTERIOR = ((-24, 0), (24, 0), (0, 32), (0, 7))
DEMAND = [((0, 2), 7), ((1, 3), 7)]
SUPPLY = [((0, 2), 21), ((1, 3), 21), ((0, 1), 7), ((0, 3), 7)]


class DualQuoteTests(unittest.TestCase):
    def test_rectangle_midpoint_and_endpoints(self):
        # Divide prices by 7. The demand correction shifts each exponent by 2.
        mass = 2 * 2**15 + 2**3 + 2**4
        middle = 2 * 2**14 + 2**5 + 2**6
        endpoint = 2**11 + 2**17 + 2**5 + 2**6
        self.assertEqual((mass, middle, endpoint), (65560, 32864, 133216))
        q = four_site_quote_exact(RECT, DEMAND, SUPPLY, 1)
        self.assertIsInstance(q, ExactFourSiteQuote)
        self.assertEqual(q.diagonals, ((0, 2), (1, 3)))
        self.assertEqual((q.scale, q.gap, q.share), (7, 2, sp.S.Half))
        self.assertEqual((q.adjusted_scale, q.trimmed_mass), (7, 0))
        self.assertEqual((q.demand, q.loads), (70, (7, 7)))
        self.assertEqual(q.supply, 7 + 7 * sp.log(mass) / sp.log(2))
        self.assertEqual(q.previous_bound, q.supply + 14)
        self.assertEqual(q.upper_bound, q.adjusted_supply + 14)
        self.assertEqual(q.mass_ratio, sp.Rational(middle, mass))
        self.assertLess(q.upper_bound, q.supply)
        for share in (0, 1):
            edge = four_site_quote_exact(RECT, DEMAND, SUPPLY, 1, share=share)
            self.assertEqual(edge.mass_ratio, sp.Rational(endpoint, mass))
            self.assertGreater(edge.upper_bound, edge.supply)
            self.assertLess(edge.upper_bound, q.previous_bound)

    def test_selector_only_translates_prices(self):
        base = four_site_quote_exact(RECT, DEMAND, SUPPLY)
        extra = four_site_quote_exact(RECT, DEMAND, SUPPLY, 3)
        self.assertEqual(extra.demand, base.demand)
        self.assertEqual(extra.mass_ratio, base.mass_ratio)
        for field in ("supply", "adjusted_supply", "upper_bound", "previous_bound"):
            self.assertEqual(getattr(extra, field) - getattr(base, field), 21)

    def test_triples_and_full_support(self):
        # Each triple costs six per bit and contributes half its bits to one load.
        demand = [((0, 1, 2), 3), ((1, 2, 3), 5), (range(4), 4)]
        supply = [((1, 2, 3), 5)]
        q = four_site_quote_exact(RECT, demand, supply, 1, share=sp.Rational(1, 3))
        self.assertEqual(q.loads, (sp.Rational(3, 2), sp.Rational(5, 2)))
        self.assertEqual((q.demand, q.supply), (76, 37))
        self.assertEqual(q.adjusted_supply, 37 - sp.Rational(10, 3))
        self.assertEqual((q.upper_bound, q.previous_bound), (38, 40))
        self.assertEqual(q.mass_ratio, 2**sp.Rational(1, 7))

        # A full-support supply receives no deduction. The old penalty is
        # attained at the endpoint corresponding to the lighter demand load.
        quotes = [four_site_quote_exact(RECT, demand, [(range(4), 11)], share=z)
                  for z in (0, sp.S.Half, 1)]
        self.assertEqual([p.upper_bound for p in quotes], [82, 81, 80])
        penalty = four_site_bound_exact(RECT).crossing_penalty(demand)
        for p in quotes:
            self.assertEqual(p.adjusted_supply, p.supply)
            self.assertEqual(p.previous_bound, p.supply + penalty)
            self.assertEqual(p.previous_bound, min(r.upper_bound for r in quotes))

    def test_cyclic_relabeling(self):
        demand = [((0, 2), 7), ((1, 2, 3), 7)]
        supply = [((0, 2), 14), ((1, 3), 7), ((0, 1), 7)]
        share = sp.Rational(1, 4)
        ref = four_site_quote_exact(RECT, demand, supply, share=share)
        for shift in (1, 2, 3):
            def rotate(menu):
                return [(tuple((i - shift) % 4 for i in sites), bits) for sites, bits in menu]

            # Odd rotations exchange the two original diagonals.
            z = 1 - share if shift % 2 else share
            q = four_site_quote_exact(RECT[shift:] + RECT[:shift],
                                      rotate(demand), rotate(supply), share=z)
            self.assertEqual(q.loads, ref.loads[::-1] if shift % 2 else ref.loads)
            self.assertEqual(q.demand, ref.demand)
            self.assertEqual(q.supply, ref.supply)
            self.assertEqual(q.upper_bound, ref.upper_bound)
            self.assertEqual(q.mass_ratio, ref.mass_ratio)

    def test_multiplicities_and_zero_bits(self):
        # Every zero-price branch still contributes one to the mass.
        supply = [((), 7), ((1,), 2), ((0, 2), 0), ((0, 2), 0)]
        q = four_site_quote_exact(RECT, [], iter(supply))
        self.assertEqual((q.demand, q.supply, q.adjusted_supply), (0, 14, 14))
        self.assertEqual(q.mass_ratio, 1)

    def test_coincident_sites(self):
        q = four_site_quote_exact(((1, 2),) * 4, DEMAND, SUPPLY, 1)
        self.assertEqual((q.scale, q.gap, q.mass_ratio), (0, 0, 1))
        self.assertEqual((q.demand, q.supply, q.adjusted_supply), (0, 0, 0))
        self.assertEqual((q.upper_bound, q.previous_bound), (0, 0))

    def test_interior_charges(self):
        # Both triples, side 02 and the full support cross the trimmed cut.
        demand = [((0, 1), 1), ((2, 3), 3), ((0, 2), 1),
                  ((0, 1, 2), 2), ((0, 2, 3), 4), (range(4), 1)]
        q = four_site_quote_exact(INTERIOR, demand, [((0, 2, 3), 3)], 2,
                                  share=sp.Rational(1, 3))
        self.assertEqual(q.diagonals, ((0, 1), (2, 3)))
        self.assertEqual((q.scale, q.adjusted_scale, q.trimmed_mass, q.gap), (64, 63, 1, 10))
        self.assertEqual((q.demand, q.loads), (535, (2, 5)))
        self.assertEqual(q.supply, 3 * 45 + 2 * 64)
        self.assertEqual(q.adjusted_supply, 3 * 44 - 10 + 2 * 63)
        self.assertEqual(q.upper_bound, q.adjusted_supply + 8 + 40)
        self.assertEqual(q.previous_bound, sp.Rational(17, 15) * q.supply)
        self.assertEqual(q.mass_ratio, 2**sp.Rational(33, 64))

    def test_interior_branch_multiplicity(self):
        demand = [((0, 1), 1), ((2, 3), 2), ((0, 1, 2), 2), ((0, 2), 4), (range(4), 3)]
        q = four_site_quote_exact(INTERIOR, demand, [((0, 1, 2), 10)] * 2, 1)
        self.assertEqual((q.demand, q.loads), (578, (2, 2)))
        self.assertEqual((q.supply, q.adjusted_supply), (768, 731))
        self.assertEqual(q.upper_bound, 731 + 9 + 20)
        self.assertEqual(q.mass_ratio, 2**sp.Rational(-1, 8))

    def test_interior_log_sum_at_two_scales(self):
        # Prices (192, 128) become (189, 126). Both masses are 12, but
        # one price unit is lost from the scale in the second log sum.
        q = four_site_quote_exact(INTERIOR, [], [((0, 1), 4), (range(4), 2)],
                                  share=sp.Rational(3, 40))
        self.assertEqual(q.supply, 64 * sp.log(12) / sp.log(2))
        self.assertEqual(q.adjusted_supply, 63 * sp.log(12) / sp.log(2))
        self.assertEqual(sp.simplify(q.mass_ratio - 12**sp.Rational(-1, 64)), 0)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            four_site_quote_exact(RECT[:3], DEMAND, SUPPLY)
        with self.assertRaises(ValueError):
            four_site_quote_exact(RECT, DEMAND, [])
        for share in (-1, sp.Rational(5, 4), sp.nan, sp.Symbol("z", real=True)):
            with self.subTest(share=share), self.assertRaises(ValueError):
                four_site_quote_exact(RECT, DEMAND, SUPPLY, share=share)
        for bits in (-1, True, 0.5):
            with self.subTest(bits=bits), self.assertRaises(ValueError):
                four_site_quote_exact(RECT, DEMAND, SUPPLY, bits)
        for bad in (((0, 0), 2), ((4,), 2), ((1, 3), -1), ((0, 3), 2.5)):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    four_site_quote_exact(RECT, [bad], SUPPLY)
                with self.assertRaises(ValueError):
                    four_site_quote_exact(RECT, DEMAND, [bad])


class DualOptimizationTests(unittest.TestCase):
    def test_symmetric_and_one_sided_menus(self):
        for menu, z in ((SUPPLY, sp.S.Half), (SUPPLY[:1], 1), (SUPPLY[1:2], 0)):
            with self.subTest(z=z):
                q = optimize_four_site_quote_exact(RECT, DEMAND, menu, 1)
                self.assertEqual(q.share, z)
                self.assertEqual(q.optimal_interval, (z, z))
                self.assertEqual(q.mass_ratio,
                                 four_site_quote_exact(RECT, DEMAND, menu, 1, share=z).mass_ratio)
        self.assertIsNone(four_site_quote_exact(RECT, DEMAND, SUPPLY).optimal_interval)

    def test_noncentral_dyadic_optimum(self):
        # Eight copies of the first diagonal and one of the second.
        # Their contributions balance at 8 * 2**(-6z) = 2**(-6(1-z)).
        menu = SUPPLY[:1] * 8 + SUPPLY[1:2]
        q = optimize_four_site_quote_exact(RECT, iter(DEMAND), iter(menu), steps=2)
        z = sp.Rational(3, 4)
        self.assertEqual(q.share, z)
        self.assertEqual(q.optimal_interval, (z, z))
        self.assertLess(q.mass_ratio, four_site_quote_exact(RECT, DEMAND, menu).mass_ratio)

    def test_nondyadic_optimum_and_enclosure(self):
        # The minimizing share is 5/12 when the second diagonal occurs twice.
        menu = SUPPLY[:2] + SUPPLY[1:2]
        for steps in (0, 4, 8):
            with self.subTest(steps=steps):
                q = optimize_four_site_quote_exact(RECT, DEMAND, menu, steps=steps)
                lo, hi = q.optimal_interval
                self.assertLess(lo, sp.Rational(5, 12))
                self.assertLess(sp.Rational(5, 12), hi)
                self.assertEqual(hi - lo, sp.Rational(1, 2**steps))
                self.assertIn(q.share, (lo, hi))
                self.assertLessEqual(q.upper_bound, q.previous_bound)
                for z in (lo, hi):
                    self.assertLessEqual(q.mass_ratio, four_site_quote_exact(
                        RECT, DEMAND, menu, share=z).mass_ratio)

    def test_post_trim_scale_and_zero_gap(self):
        # The raw distances are 48 and 25, so the shorter diagonal is optimal
        # to leave intact. Both demand loads here are equal.
        q = optimize_four_site_quote_exact(INTERIOR, [((0, 1), 1), ((2, 3), 1)],
                                           [((0, 1), 4), ((2, 3), 4)])
        self.assertEqual((q.adjusted_scale, q.share, q.optimal_interval), (63, 1, (1, 1)))
        for p in ([(0, 0)] * 4, [(i, 0) for i in range(4)]):
            q = optimize_four_site_quote_exact(p, DEMAND, SUPPLY)
            self.assertEqual(q.mass_ratio, 1)
            self.assertEqual(q.optimal_interval, (q.share, q.share))

    def test_search_input_validation(self):
        for steps in (-1, 0.5, True):
            with self.subTest(steps=steps), self.assertRaises(ValueError):
                optimize_four_site_quote_exact(RECT, DEMAND, SUPPLY, steps=steps)
