"""Independent finite checks of cut choices and the common demand matrix."""
from collections import defaultdict
from itertools import product
from math import log2
import unittest

from sympy import Matrix, eye, zeros


def route_bits(cut, supports, t, x, selector, word):
    """Count the separate target letters, selector and crossing source labels."""
    crosses = [bool(s & cut and s - cut) for s in supports]
    missing = sum(b for b, hit in zip(t, crosses) if not hit)
    return len(word) * (missing + selector) + sum(x[i] for i in word if crosses[i])


def branch_entry(i, row, col):
    """Contract the three local maps on (0,1), (1,2) or (1,1).

    Site 0 reads a, site 1 reads c, b, h, and site 2 reads d.
    The third letter is at site 1 alone, so h' comes only from the mask.
    """
    a, b, h = row
    c, d, other = col
    if h != other:
        return 0
    # Opposite local changes of basis give a signed sum on the active wire.
    left = ((1, 1), (0, 1))
    right = ((1, -1), (0, 1))
    if i == 0:
        return sum(left[a][z] * (right[z][c] * (b == 0)) * (d == 0) for z in range(2))
    if i == 1:
        return sum((a == 0) * ((c == 0) * b * left[b][z]) * right[z][d] for z in range(2))
    return a * (c * b) * d


class GeometryWordTests(unittest.TestCase):
    def test_common_matrix_and_different_cuts(self):
        supports = ({0, 1}, {1, 2}, {1})
        cuts = ({0}, {0, 1})
        t, x = (1, 1, 1), (1, 1, 0)
        keys = list(product(range(2), repeat=3))
        matrices = [Matrix([[branch_entry(i, u, v) for v in keys] for u in keys])
                    for i in range(3)]
        self.assertEqual(sum(matrices, zeros(8)), eye(8))
        costs = [[2**route_bits(cut, supports, t, x, 0, (i,)) for cut in cuts]
                 for i in range(3)]
        self.assertEqual(costs, [[8, 4], [4, 8], [4, 4]])
        for matrix, bounds in zip(matrices, costs):
            self.assertLessEqual(matrix.rank(), min(bounds))
        self.assertLess(sum(map(min, costs)), min(map(sum, zip(*costs))))

    def test_word_sum(self):
        # Unequal gaps, a three-site label and a coincident pair on the line.
        # The second family is a star with cuts that are not nested.
        families = [
            (({0, 1}, {1, 2}, {0, 1, 2}, {1}), [({0}, 1), ({0, 1}, 2)]),
            (({0, 1}, {0, 2}, {0, 3}, {0, 1}),
             [({0, 1, 2}, 1), ({0, 2, 3}, 2), ({0, 1, 3}, 1)]),
        ]
        for supports, cuts in families:
            delta = sum(weight for _, weight in cuts)
            widths = [sum(weight for cut, weight in cuts if s & cut and s - cut)
                      for s in supports]
            for t, x in [((1, 2, 1, 1), (4, 3, 0, 2)), ((0, 1, 2, 0), (2, 0, 3, 1))]:
                target = sum(b*w for b, w in zip(t, widths))
                for k, n in product((0, 1), range(5)):
                    total = 0
                    for word in product(range(len(supports)), repeat=n):
                        cost = min(route_bits(c, supports, t, x, k, word) for c, _ in cuts)
                        # Clear the denominator to check the per-word exponent exactly.
                        budget = n * (delta * (sum(t) + k) - target)
                        budget += sum(x[i]*widths[i] for i in word)
                        self.assertLessEqual(delta * cost, budget)
                        total += 2**cost
                    quote = delta * (k + log2(sum(2**(b*w/delta) for b, w in zip(x, widths))))
                    self.assertLessEqual(log2(total), n*(sum(t) + (quote-target)/delta) + 1e-12)

    def test_extract_tag_and_reorder_readings(self):
        # Two adjacent wires. Every site sees the branch and selector.
        # A word with the same histogram can permute the data differently.
        alphabet = list(product(range(2), range(2)))
        edges = ({0, 1}, {1, 2})
        weights = (2, 4)
        n = 3
        groups = defaultdict(list)
        for word in product(alphabet, repeat=n):
            groups[tuple(sorted(word))].append(word)

        def weight(word):
            result = 1
            for _, i in word:
                result *= weights[i]
            return result

        pattern = max(groups, key=lambda h: len(groups[h]) * weight(h))
        group = groups[pattern]
        tag_count = 2**(len(group).bit_length() - 1)
        self.assertGreater(tag_count, 1)
        total = sum(weights[i] for _, i in alphabet)**n
        self.assertLessEqual(total, 2*(n+1)**len(alphabet) * tag_count * weight(pattern))

        # At the center all data are visible. At each end only the
        # positions of the incident wire are visible.
        def local_keys(site):
            seen = [j for j, (_, i) in enumerate(pattern) if site in edges[i]]
            for tag in range(tag_count):
                order = sorted(range(n), key=group[tag].__getitem__)
                for bits in product(range(2), repeat=len(seen)):
                    data = dict(zip(seen, bits))
                    source = [None]*n
                    for j, dest in enumerate(order):
                        source[dest] = (*group[tag][dest], data.get(j))
                    yield tag, data, source

        for keys in product(*(local_keys(site) for site in range(3))):
            target = (len({key[0] for key in keys}) == 1 and
                      all(bit == keys[1][1][j] for _, data, _ in keys for j, bit in data.items()))
            source = True
            for column in zip(*(key[2] for key in keys)):
                if len({cell[:2] for cell in column}) != 1:
                    source = False
                    break
                readers = edges[column[0][1]]
                if len({column[site][2] for site in readers}) != 1:
                    source = False
                    break
            self.assertEqual(source, target, keys)
