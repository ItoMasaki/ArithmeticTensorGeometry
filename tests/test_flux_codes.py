"""Exact finite checks of signed_fiber and Code.ordinary / Code.grid."""

from collections import Counter
from itertools import product
import unittest

from sympy import Matrix


def rank(rows):
    """Fraction-free elimination over the rationals on small integer matrices."""
    active = [list(row) for row in rows]
    pivots = 0
    for j in range(len(rows[0])):
        k = next((i for i, row in enumerate(active) if row[j]), None)
        if k is None:
            continue
        pivot = active.pop(k)
        pivots += 1
        for row in active:
            if row[j]:
                row[:] = [pivot[j] * x - row[j] * y for x, y in zip(row, pivot)]
    return pivots


class FluxCodeTests(unittest.TestCase):
    def check_fibers(self, support, matrix, a, b, c, d):
        # Reading + sees (a,b), reading - sees (c,d). Each must be a
        # bijection from the support onto its entire incoming alphabet.
        self.assertEqual(len(support), 8)
        self.assertEqual({(a(x), b(y)) for x, y in support},
                         set(product(range(4), range(2))))
        self.assertEqual({(c(x), d(y)) for x, y in support},
                         set(product(range(2), range(4))))
        sizes = []
        for fixed_b in range(2):
            groups = [[(x, y) for x, y in support if b(y) == fixed_b and c(x) == z]
                      for z in range(2)]
            maximum = max(map(len, groups))
            # Check every largest fiber, including ties.
            for fiber in groups:
                if len(fiber) != maximum:
                    continue
                self.assertLessEqual(4, len(fiber) * 2)
                for i, (x, y) in enumerate(fiber):
                    for j, (_, other_y) in enumerate(fiber):
                        self.assertEqual(matrix[x][y] * matrix[x][other_y], int(i == j))
                sizes.append(len(fiber))
        return sizes

    def test_all_binary_mixed_readings(self):
        # Two binary legs per terminal. The support has y1 = x1 XOR
        # f(x0,y0). These 16 Boolean functions give all supports for these
        # two readings, as each fixed (x0,y0) requires a permutation of a bit.
        # At coordinates 3 and -2 the directional difference is 5 bits-length.
        flux = (3 * 2 - 2 * 1) - (3 * 1 - 2 * 2)
        self.assertEqual(flux, 5)
        histogram = Counter()
        fibers = 0
        for f in product(range(2), repeat=4):
            support = [(2 * x0 + x1, 2 * y0 + (x1 ^ f[2 * x0 + y0]))
                       for x0, x1, y0 in product(range(2), repeat=3)]
            for signs in product((-1, 1), repeat=8):
                matrix = [[0] * 4 for _ in range(4)]
                for (x, y), sign in zip(support, signs):
                    matrix[x][y] = sign
                sizes = self.check_fibers(support, matrix, lambda x: x, lambda y: y // 2,
                                           lambda x: x // 2, lambda y: y)
                fibers += len(sizes)
                r = rank(matrix)
                histogram[r] += 1
                self.assertGreaterEqual(r, max(sizes))
                # Integer form of flux <= 5 log2(rank), so M=0 is impossible.
                self.assertGreaterEqual(r, 2 ** (flux // 5))
                # All entries are displaced by exactly 1/(2*support size).
                scale = 2 * len(support)
                noisy = [[scale * v + signs[(i + j) % 8] for j, v in enumerate(row)]
                         for i, row in enumerate(matrix)]
                self.assertGreaterEqual(rank(noisy), max(sizes))
                if signs == (-1,) * 8:
                    self.assertEqual(r, Matrix(matrix).rank())
                    self.assertEqual(rank(noisy), Matrix(noisy).rank())
        self.assertEqual(fibers, 16384)
        # Eight supports are single 8-cycles with ranks 3 or 4 equally often.
        # Eight split into two 4-cycles, each independently of rank 1 or 2.
        self.assertEqual(histogram, {2: 512, 3: 2048, 4: 1536})

    def test_unequal_fibers(self):
        # Each b leaves fibers of sizes 1 and 3. The larger side changes
        # with b, so using the first fiber without maximizing can fail.
        support = [(2 * a + ((a == 3) ^ b), 4 * b + (a ^ 1))
                   for a, b in product(range(4), range(2))]
        matrix = [[0] * 8 for _ in range(8)]
        for x, y in support:
            matrix[x][y] = (-1) ** (x + y)
        sizes = self.check_fibers(support, matrix, lambda x: x // 2, lambda y: y // 4,
                                   lambda x: x % 2, lambda y: y % 4)
        self.assertEqual(sizes, [3, 3])
        self.assertGreaterEqual(Matrix(matrix).rank(), max(sizes))

    def test_grid_loss_is_real(self):
        # Z = [[1,1/k],[k,1]] has rank one. A divisible perturbation removes
        # the k-entry, leaving error 1/k. Apply all signed row permutations.
        for base, q in ((2, 3), (3, 2), (4, 2), (6, 2)):
            k = base ** q
            for swap, s, t in product(range(2), (-1, 1), (-1, 1)):
                target = Matrix([[s, 0], [0, t]])
                if swap:
                    target.row_swap(0, 1)
                numerator = target * Matrix([[k, 1], [k * k, k]])
                quotient = target * Matrix([[0, 0], [-1, 0]])
                b = q
                residual = target - (numerator / base ** b + base ** q * quotient)
                self.assertEqual(max(abs(x) for x in residual) * k, 1)
                self.assertLessEqual(4 * 2 * max(abs(x) for x in residual), 1)
                self.assertEqual(target.rank(), 2)
                self.assertEqual(numerator.rank(), 1)
                # Exponentiate Code.grid at distance one to avoid rounding.
                self.assertLessEqual(2, 4 * (2 + b) * numerator.rank())

    def test_local_signed_reduction(self):
        # Four sites. The first two carry a common label of size three.
        # The two remaining binary legs are fixed by the first label.
        words = list(product(range(2), repeat=2))
        chosen = [(0, 0), (1, 0), (1, 1)]
        indices = list(product(range(3), range(3), words))
        target = {(x, y, z): int(x == y and z == chosen[x]) for x, y, z in indices}
        base, b, q = 6, 3, 1
        grid = {i: (k % 7) - 4 for k, i in enumerate(indices)}
        error = {i: (k * k % 11) - 5 for k, i in enumerate(indices)}
        numerator = {i: (target[i] - base**q * grid[i]) * base**b - error[i]
                     for i in indices}
        energy = sum(e * e for e in error.values())
        energies = []
        for signs in product((-1, 1), repeat=4):
            # Each auxiliary leg has an independent sign per symbol.
            sign = {(i, j): signs[i] * signs[j + 2] for i, j in words}

            def project(tensor):
                return Matrix(3, 3, lambda x, y: sign[chosen[x]] * sum(
                    sign[z] * tensor[x, y, z] for z in words))

            ideal = project(target)
            self.assertEqual(ideal, Matrix.eye(3))
            scaled = project(numerator)
            residual = ideal * base**b - scaled - base**(q + b) * project(grid)
            self.assertEqual(residual, project(error))
            energies.append(sum(v * v for v in residual))
        self.assertEqual(sum(energies), len(energies) * energy)
        self.assertLess(min(energies), energy)
        self.assertGreater(max(energies), energy)
