"""Exact cut-rank checks independent of the Lean rectangle certificates."""
import unittest
from itertools import product
from math import log2


def cuts(n):
    return range(1, (1 << n) - 1)


def crosses(support, left):
    return bool(support & left and support & ~left)


def target_entries(n, edges, bits):
    """Generate nonzero coordinates by broadcasting each independent label."""
    for labels in product(*(range(2**b) for b in bits)):
        yield tuple(tuple(v for v, s in zip(labels, edges) if s & (1 << i))
                    for i in range(n))


def supply_entries(n, edges, bits, selector):
    """The selector and branch are visible even where the letter is hidden."""
    for j in range(2**selector):
        for branch, (s, b) in enumerate(zip(edges, bits)):
            for v in range(2**b):
                yield tuple((j, branch, v if s & (1 << i) else None)
                            for i in range(n))


def cut_rank(entries, left):
    # Repeated broadcasts on empty supports represent a single unit entry.
    rows, cols = {}, {}
    for key in entries:
        row = tuple(v for i, v in enumerate(key) if left & (1 << i))
        col = tuple(v for i, v in enumerate(key) if not left & (1 << i))
        rows.setdefault(row, {})[cols.setdefault(col, len(cols))] = 1
    # Fraction-free elimination over Q, ignoring all-zero rows/columns.
    pivots = {}
    for row in rows.values():
        while row:
            j = min(row)
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            r = {c: p[j]*row.get(c, 0) - row[j]*p.get(c, 0) for c in p.keys() | row.keys()}
            row = {c: v for c, v in r.items() if v}
    return len(pivots)


def gaps(x):
    for left in cuts(len(x)):
        hi = max(v for i, v in enumerate(x) if left & (1 << i))
        lo = min(v for i, v in enumerate(x) if not left & (1 << i))
        if hi < lo:
            yield left, lo - hi


def diameter(x, s):
    values = [v for i, v in enumerate(x) if s & (1 << i)]
    return max(values) - min(values) if values else 0


class GeometryCutTests(unittest.TestCase):
    def test_all_two_label_supports_on_three_sites(self):
        for edges in product(range(8), repeat=2):
            for bits in ((1, 1), (0, 2), (2, 1)):
                target = list(target_entries(3, edges, bits))
                sources = [list(supply_entries(3, edges, bits, k)) for k in (0, 1)]
                for left in cuts(3):
                    sizes = [2**b if crosses(s, left) else 1 for s, b in zip(edges, bits)]
                    case = edges, bits, left
                    self.assertEqual(cut_rank(target, left), sizes[0]*sizes[1], case)
                    for k, source in enumerate(sources):
                        self.assertEqual(cut_rank(source, left), 2**k * sum(sizes), (case, k))

    def test_gap_identity_with_ties(self):
        for x in product((-3, 0, 2), repeat=4):
            weights = list(gaps(x))
            for s in range(16):
                value = sum(g for left, g in weights if crosses(s, left))
                self.assertEqual(value, diameter(x, s), (x, s))

    def test_weighted_target_price(self):
        x = (3, -2, 0, 3)
        edges = (0b0011, 0b0011, 0b0110, 0b1001, 0)
        bits = (1, 2, 1, 2, 1)
        entries = list(target_entries(len(x), edges, bits))
        price = sum(g*log2(cut_rank(entries, left)) for left, g in gaps(x))
        self.assertEqual(price, sum(b*diameter(x, s) for s, b in zip(edges, bits)))

    def test_supply_log_sum_depends_on_crossing_pattern(self):
        x, bits, k = (0, 1, 2), (2, 2), 1
        delta = max(x) - min(x)
        for edges in ((0b101, 0b111), (0b011, 0b110)):
            entries = list(supply_entries(len(x), edges, bits, k))
            price = sum(g*log2(cut_rank(entries, left)) for left, g in gaps(x))
            formula = delta*(k + log2(sum(2**(b*diameter(x, s)/delta)
                                          for b, s in zip(bits, edges))))
            if edges == (0b101, 0b111):
                self.assertEqual(price, formula)
            else:
                # Each adjacent branch crosses only its own unit gap.
                self.assertEqual(price, 2*log2(10))
                self.assertEqual(formula, 6)
                self.assertGreater(price, formula)
