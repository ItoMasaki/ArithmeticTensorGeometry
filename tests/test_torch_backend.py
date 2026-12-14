import unittest

try:
    import torch
except ModuleNotFoundError as exc:
    if exc.name != "torch":
        raise
    raise unittest.SkipTest("optional dependency torch is missing") from exc

from arithmetic_tensor_geometry import SharedIndex, SharedProduct, torch_backend


class TorchBackendTests(unittest.TestCase):
    def test_cost_and_gradients(self):
        model = SharedProduct(
            [(0, 0), (3, 0), (0, 4), (1, 1)],
            [SharedIndex((0, 1, 2, 3), 3), SharedIndex((0, 1), 4)],
        )
        points = torch.tensor(model.points, dtype=torch.float64, requires_grad=True)
        value = torch_backend.cost(model, points)
        self.assertEqual(value.dtype, points.dtype)
        self.assertEqual(value.device, points.device)
        self.assertAlmostEqual(value.item(), model.cost())
        self.assertTrue(
            torch.autograd.gradcheck(lambda p: torch_backend.cost(model, p), (points,))
        )
        value.backward()
        # The interior point does not contribute to the hull perimeter.
        torch.testing.assert_close(points.grad[3], torch.zeros_like(points[3]))

    def test_cost_uses_new_positions_and_handles_collisions(self):
        model = SharedProduct([(0, 0), (1, 0)], [SharedIndex((0, 1), 2)])
        points = torch.zeros((2, 2), requires_grad=True)
        value = torch_backend.cost(model, points)
        self.assertEqual(value.item(), 0.0)
        value.backward()
        torch.testing.assert_close(points.grad, torch.zeros_like(points))
        with self.assertRaises(TypeError):
            torch_backend.cost(model, points.long())
        with self.assertRaises(ValueError):
            torch_backend.cost(model, points[:1])
        with self.assertRaises(ValueError):
            torch_backend.cost(model, torch.full_like(points, float("nan")))

    def test_grouping_and_restriction(self):
        model = SharedProduct(
            [(0, 0), (1, 0), (0, 1)],
            [SharedIndex((0, 1), 2), SharedIndex((1, 2), 3)],
        )
        tensor = torch_backend.dense(model, dtype=torch.float64, device="cpu")
        self.assertEqual(tensor.shape, (2, 6, 3))
        self.assertEqual(tensor.count_nonzero().item(), 6)
        self.assertEqual(torch_backend.dense(model).dtype, torch.get_default_dtype())
        maps = [
            torch.arange(m * n, dtype=tensor.dtype).reshape(m, n).requires_grad_()
            for m, n in zip((3, 2, 1), tensor.shape)
        ]
        actual = torch_backend.restrict(tensor, maps)
        expected = torch.einsum("abc,ia,jb,kc->ijk", tensor, *maps)
        torch.testing.assert_close(actual, expected)
        for result, reference in zip(
            torch.autograd.grad(actual.sum(), maps),
            torch.autograd.grad(expected.sum(), maps),
        ):
            torch.testing.assert_close(result, reference)
        with self.assertRaises(ValueError):
            torch_backend.restrict(tensor, maps[:2])
        with self.assertRaises(ValueError):
            torch_backend.restrict(tensor, reversed(maps))
