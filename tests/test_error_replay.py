import unittest

import numpy as np

from arithmetic_tensor_geometry import (
    ExactSharedProduct, SharedIndex, SharedProduct, lean_error_certificate,
)


class ErrorReplayTests(unittest.TestCase):
    def setUp(self):
        self.y = SharedProduct([(0, 0), (1, 0)], [SharedIndex((0, 1), 2)])
        self.zero = [[0, 0], [0, 0]]

    def test_rank_drop(self):
        proof = lean_error_certificate(self.y, [[16, -256], [-1, 16]],
                                       [[0, 16], [0, 0]], [0], b=4, q=4)
        self.assertIn("replay Y A H 4 4 1 512", proof)
        self.assertIn("integer_lower : 0 < (scaled A 4).rank", proof)
        self.assertIn("def H : Mat := ![![0, 1], ![0, 0]]", proof)

    def test_best_block_and_transpose(self):
        y = ExactSharedProduct([(0, 0), (1, 0), (2, 0)],
                               [SharedIndex((0, 1), 2), SharedIndex((1, 2), 2)])
        a = y.dense().astype(object)
        a.flat[0] = 0
        for left, name in [([0], "cols"), ([2, 1], "rows")]:
            proof = lean_error_certificate(y, a, np.zeros_like(a), iter(left), b=0, q=1)
            self.assertIn(f"def {name} : Fin 2 → Fin 8 := ![⟨3, by decide⟩, ⟨7, by decide⟩]", proof)
            self.assertIn("replay Y A H 0 1 1 4", proof)

    def test_integer_endpoints(self):
        proof = lean_error_certificate(self.y, self.y.dense(), self.zero, [0], b=0, q=1)
        self.assertIn("integer_lower : 1 <", proof)
        proof = lean_error_certificate(self.y, [[1, 0], [0, 0]], self.zero, [0], b=0, q=1)
        self.assertNotIn("integer_lower", proof)
        self.assertIn("rankBound 2 0 1", proof)

    def test_high_precision(self):
        d = 1 << 1200
        proof = lean_error_certificate(self.y, [[d, -1], [0, d]], self.zero, [0], b=1200, q=1)
        self.assertIn(f"replay Y A H 1200 1 1 {2*d*d}", proof)

    def test_invalid_data(self):
        for a, g, b, q in [(self.zero, self.zero, 0, 1),
                           (self.y.dense(), [[0, 1], [0, 0]], 0, 1),
                           (self.y.dense(), self.zero, 0, 0),
                           (self.y.dense(), self.zero, -1, 1),
                           (self.y.dense(), [[0]], 0, 1)]:
            with self.assertRaises(ValueError):
                lean_error_certificate(self.y, a, g, [0], b=b, q=q)
        with self.assertRaises(TypeError):
            lean_error_certificate(self.y, self.y.dense().astype(float), self.zero, [0], b=0, q=1)
