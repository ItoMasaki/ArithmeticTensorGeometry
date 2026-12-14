"""Small exact models of the signed Gram and boundary sweep lemmas."""

from itertools import permutations, product
from math import prod
from random import Random
import unittest

import numpy as np


def signed_permutations(size):
    for perm in permutations(range(size)):
        for signs in product((-1, 1), repeat=size):
            yield np.eye(size, dtype=int)[list(perm)] * np.array(signs)[:, None]


class SignedGramTests(unittest.TestCase):
    def test_independent_leg_draws(self):
        # Distinct column norms and nonorthogonal columns test both averaging
        # the diagonal and cancelling off-diagonal entries. No floating point.
        matrix = np.array([[2, -3, 1, 0, 5, -2], [1, 1, -2, 3, 0, 4]])
        gram = np.zeros((6, 6), dtype=int)
        draws = 0
        for a, b in product(signed_permutations(2), signed_permutations(3)):
            inputs = np.kron(a, b)
            for output in signed_permutations(2):
                twisted = output @ matrix @ inputs
                gram += twisted.T @ twisted
                draws += 1
        self.assertEqual(draws, 3072)
        np.testing.assert_array_equal(
            6 * gram, draws * (matrix ** 2).sum() * np.eye(6, dtype=int)
        )


PORTS = range(3)


def port(tile, i):
    """The check at tile + e_i and its port index."""
    return tuple(v + int(j == i) for j, v in enumerate(tile)), i


def relabel(q, rng):
    # From the edge symbol to the local symbol and sign at this end.
    return rng.sample(range(q), q), [rng.choice((-1, 1)) for _ in range(q)]


def enumerate_solutions(q, tiles, checks, sources, tile_maps, check_maps):
    """Contract copy and parity factors directly, without choosing a direction."""
    for values in product(range(q), repeat=len(tiles)):
        symbols = dict(zip(tiles, values))
        internal = {p: tile_maps[p][0].index(symbols[t]) for p, t in sources.items()}
        sign = prod(tile_maps[p][1][s] for p, s in internal.items())
        choices = []
        for y in checks:
            legs = [(y, i) for i in PORTS]
            free = [p for p in legs if p not in sources]
            valid = []
            for word in product(range(q), repeat=len(free)):
                external = dict(zip(free, word))
                edges = internal | external
                if sum(check_maps[p][0][edges[p]] for p in legs) % q == 0:
                    valid.append((external, prod(check_maps[p][1][edges[p]] for p in legs)))
            choices.append(valid)
        for completion in product(*choices):
            edge = internal.copy()
            for external, _ in completion:
                edge.update(external)
            yield edge, sign * prod(s for _, s in completion)


def sweep(q, ordered, peak, edge, sources, tile_maps, check_maps):
    """Solve the missing port at each check and propagate the tile copies."""
    for y in ordered:
        known = sum(check_maps[y, i][0][edge[y, i]] for i in PORTS if i != peak)
        p = y, peak
        edge[p] = check_maps[p][0].index(-known % q)
        if p in sources:
            value = tile_maps[p][0][edge[p]]
            for i in PORTS:
                if i != peak:
                    other = port(sources[p], i)
                    edge[other] = tile_maps[other][0].index(value)
    return (prod(signs[edge[p]] for p, (_, signs) in tile_maps.items())
            * prod(signs[edge[p]] for p, (_, signs) in check_maps.items()))


class BoundaryTests(unittest.TestCase):
    def test_box_in_every_chamber(self):
        # Adjacent tiles differ by e_i - e_j. The four layers of the
        # translated [2]^3 box are independent, so enumerate each separately.
        box = list(product(range(2), repeat=3))
        for q in (2, 3):
            rng = Random(q)
            total_inputs = 0
            coefficients = set()
            for degree in range(4):
                tiles = [t for t in box if sum(t) == degree]
                sources = {port(t, i): t for t in tiles for i in PORTS}
                checks = sorted({y for y, _ in sources})
                tile_maps = {p: relabel(q, rng) for p in sources}
                check_maps = {p: relabel(q, rng) for p in product(checks, PORTS)}
                boundary = [p for p in check_maps if p not in sources]
                args = sources, tile_maps, check_maps
                support = {}
                for edge, sign in enumerate_solutions(q, tiles, checks, *args):
                    word = tuple(edge[p] for p in boundary)
                    self.assertNotIn(word, support)
                    support[word] = sign, tuple(edge[p] for p in sources)
                inputs = 2 * (len(checks) - len(tiles))
                total_inputs += inputs
                self.assertEqual(len(support), q ** inputs)
                coefficients.update(s for s, _ in support.values())

                for direction in permutations(PORTS):
                    peak = direction.index(max(direction))
                    incoming = [p for p in boundary if p[1] != peak]
                    self.assertEqual(len(incoming), inputs)
                    ordered = sorted(checks, key=lambda y: sum(
                        a * b for a, b in zip(direction, y)), reverse=True)
                    for values in product(range(q), repeat=inputs):
                        edge = dict(zip(incoming, values))
                        sign = sweep(q, ordered, peak, edge, *args)
                        self.assertEqual(tuple(edge[p] for p in incoming), values)
                        word = tuple(edge[p] for p in boundary)
                        self.assertEqual(support[word], (sign, tuple(edge[p] for p in sources)))
            self.assertEqual(coefficients, {-1, 1})
            self.assertEqual(total_inputs, 22)
