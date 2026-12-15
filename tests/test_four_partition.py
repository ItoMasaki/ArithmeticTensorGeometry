"""Exact finite checks for four-site partition decompositions."""
from itertools import combinations, product
import unittest

import numpy as np

from arithmetic_tensor_geometry import ExactSharedProduct, SharedIndex, SharedProduct, exact_rank, flatten


SQUARE = ((0, 0), (1, 0), (1, 1), (0, 1))
SITES = frozenset(range(4))
SINGLES = [frozenset([i]) for i in SITES]
PAIRS = [frozenset([i, 3]) for i in range(3)]
CUTS = SINGLES + PAIRS


def binary_slices(d):
    """All three-way slices over F₂, encoded as bit masks including zero."""
    slices = set()
    for i in range(3):
        for u in range(1 << d):
            for v in range(1 << (d * d)):
                mask = 0
                for index, x in enumerate(product(range(d), repeat=3)):
                    a, b = x[:i] + x[i + 1:]
                    if (u >> x[i]) & (v >> (a * d + b)) & 1:
                        mask |= 1 << index
                slices.add(mask)
    return slices


class FourPartitionTests(unittest.TestCase):
    def test_path_bottleneck(self):
        # Each proper cut occurs in exactly one orientation here.
        sides = CUTS + [SITES - cut for cut in CUTS]
        self.assertEqual(len(set(sides)), 14)
        path = SharedProduct(SQUARE, [SharedIndex((0, 1), 4), SharedIndex((1, 2), 2),
                                     SharedIndex((2, 3), 4)])
        for n in (0, 1, 5, 128):
            self.assertEqual(path.power(n).partition_rank_bounds(), (2**n, 2**n))
        x = path.dense()
        for cut in CUTS:
            left = flatten(x, cut)
            np.testing.assert_array_equal(flatten(x, SITES - cut), left.T)
            self.assertEqual(path.cut_rank(cut), exact_rank(left))
        self.assertEqual([path.cut_rank(cut) for cut in SINGLES], [4, 8, 8, 4])
        self.assertEqual([path.cut_rank(cut) for cut in PAIRS], [16, 32, 2])
        # Upper bound: two products across 01|23, indexed by the middle bit.
        a, b, c, d = np.ogrid[:4, :8, :8, :4]
        upper = sum((b == 2 * a + z) * (c == 4 * z + d) for z in range(2))
        np.testing.assert_array_equal(x, upper)
        # Lower bound: the four local maps read the same bit on all edges.
        minor = x[np.ix_([0, 1], [0, 3], [0, 5], [0, 1])]
        diagonal = SharedProduct(SQUARE, [SharedIndex(SITES, 2)])
        np.testing.assert_array_equal(minor, diagonal.dense())

    def test_one_balanced_term_can_have_large_rank_on_another_cut(self):
        for d in (2, 3, 5):
            pair = SharedProduct(SQUARE, [SharedIndex((0, 1), d), SharedIndex((2, 3), d)])
            x = pair.dense()
            identity = np.eye(d, dtype=int)
            np.testing.assert_array_equal(x, np.multiply.outer(identity, identity))
            self.assertEqual(exact_rank(flatten(x, (0, 1))), 1)
            self.assertEqual(exact_rank(flatten(x, (0, 2))), d * d)
            self.assertEqual(pair.partition_rank_bounds(), (1, 1))

    def test_one_bit_connectivity(self):
        # Check every pair of nonempty supports, including private and
        # repeated labels. A disconnected pair also admits a nonconstant key.
        supports = [s for k in range(1, 5) for s in combinations(range(4), k)]
        for labels in product(supports, repeat=2):
            y = SharedProduct(SQUARE, [SharedIndex(s, 2) for s in labels])
            connected = all(y.cut_rank(cut) >= 2 for cut in CUTS)
            lower, upper = y.partition_rank_bounds()
            self.assertEqual(lower >= 2, connected, labels)
            self.assertEqual(upper, min(y.cut_rank(cut) for cut in CUTS))
            self.assertLessEqual(lower, upper)
            x = y.dense()
            restricted = x[np.ix_(*([0, d - 1] for d in y.shape))]
            self.assertEqual(restricted[0, 0, 0, 0], 1)
            self.assertEqual(restricted[1, 1, 1, 1], 1)
            self.assertEqual(restricted.sum() == 2, connected, labels)

    def test_packing_two_independent_bits(self):
        # Two edge-disjoint spanning trees. No individual edge carries two
        # bits, but the two trees enforce agreement on a four-letter word.
        trees = (((0, 1), (1, 2), (2, 3)), ((0, 2), (0, 3), (1, 3)))
        y = SharedProduct(SQUARE, [SharedIndex(e, 2) for tree in trees for e in tree])
        rows = []
        for i in range(4):
            bits = [b for b, tree in enumerate(trees) for edge in tree if i in edge]
            rows.append([sum(((x >> b) & 1) << j for j, b in enumerate(reversed(bits)))
                         for x in range(4)])
        diagonal = SharedProduct(SQUARE, [SharedIndex(SITES, 4)])
        np.testing.assert_array_equal(y.dense()[np.ix_(*rows)], diagonal.dense())
        self.assertTrue(all(y.cut_rank(cut) > 4 for cut in CUTS))
        self.assertEqual(y.partition_rank_bounds(), (4, 8))

    def test_partition_bounds_inputs(self):
        labels = [SharedIndex(SITES, 3), SharedIndex((0,), 100), SharedIndex(SITES, 2)]
        for cls in (SharedProduct, ExactSharedProduct):
            self.assertEqual(cls(SQUARE, []).partition_rank_bounds(), (1, 1))
            self.assertEqual(cls(SQUARE, labels).partition_rank_bounds(), (4, 6))
            with self.assertRaisesRegex(ValueError, "four sites"):
                cls(SQUARE[:3], []).partition_rank_bounds()

    def test_general_cut_bound(self):
        # All 2^11 simple shared-support families on four sites.
        supports = [s for k in range(2, 5) for s in combinations(range(4), k)]
        for mask in range(1 << len(supports)):
            labels = [SharedIndex(s, 2) for j, s in enumerate(supports) if (mask >> j) & 1]
            y = SharedProduct(SQUARE, labels)
            lower, upper = y.partition_rank_bounds()
            m = min(y.cut_rank(cut) for cut in CUTS).bit_length() - 1
            self.assertEqual(upper, 2**m, mask)
            self.assertLessEqual(2**((m + 2) // 3), lower, mask)
            self.assertLessEqual(lower, upper, mask)

    def test_contraction_of_each_direction(self):
        # A factor on the pivot alone vanishes. For each remaining cut,
        # the smaller side after removing the pivot has one site.
        coords = np.indices((3,) * 4)
        v = np.array([1, -2, 1])
        for cut in CUTS:
            left = sum((i + 1) * coords[i] for i in cut)
            right = sum((i + 1) * coords[i] ** 2 for i in SITES - cut)
            term = (1 + left + (left ** 3 if len(cut) == 2 else 0)) * (1 + right)
            contraction = term @ v
            if cut == {3}:
                self.assertFalse(contraction.any())
            else:
                self.assertEqual(exact_rank(flatten(contraction, cut - {3})), 1)

    def test_three_letter_diagonal_over_f2(self):
        # Suppose two terms suffice. Annihilate the r singleton factors
        # at site 3. All six other directions leave a slice after contraction.
        for r in range(3):
            d = 3 - r
            for factors in product(range(8), repeat=r):
                self.assertTrue(any(v.bit_count() >= d and
                                    all((v & f).bit_count() % 2 == 0 for f in factors)
                                    for v in range(8)))
            # Keep d coordinates of the support. The resulting diagonal
            # must be a sum of at most 2-r slices. Test every possibility.
            diagonal = sum(1 << (i * (d * d + d + 1)) for i in range(d))
            if r == 0:
                slices = binary_slices(d)
                self.assertFalse(any(diagonal ^ s in slices for s in slices))
            elif r == 1:
                self.assertNotIn(diagonal, binary_slices(d))
            else:
                self.assertNotEqual(diagonal, 0)
