"""Print a Lean proof for the rank-one approximation of I₂ with two errors."""

from arithmetic_tensor_geometry import SharedIndex, SharedProduct, lean_error_certificate

target = SharedProduct([(0, 0), (1, 0)], [SharedIndex((0, 1), 2)])
print(lean_error_certificate(target, [[16, -256], [-1, 16]], [[0, 16], [0, 0]],
                             [0], b=4, q=4), end="")
