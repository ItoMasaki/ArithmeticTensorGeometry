"""Move one site to minimize three wire lengths with PyTorch autograd."""

from math import sqrt

import torch

from arithmetic_tensor_geometry import SharedIndex, SharedProduct, torch_backend


def main():
    corners = [(0, 0), (1, 0), (0.5, sqrt(3) / 2)]
    model = SharedProduct(
        [*corners, (0.2, 0.1)],
        [SharedIndex((i, 3), 2) for i in range(3)],
    )
    fixed = torch.tensor(corners, dtype=torch.float64)
    center = torch.tensor([model.points[-1]], dtype=torch.float64, requires_grad=True)
    optimizer = torch.optim.SGD([center], lr=0.1)
    for _ in range(80):
        optimizer.zero_grad()
        value = torch_backend.cost(model, torch.cat([fixed, center]))
        value.backward()
        optimizer.step()

    with torch.no_grad():
        cost = torch_backend.cost(model, torch.cat([fixed, center]))
        print(f"center = {center[0].tolist()}, total wire length = {cost.item():.8f}")
        torch.testing.assert_close(center[0], fixed.mean(dim=0), atol=1e-7, rtol=0.0)
        torch.testing.assert_close(cost, cost.new_tensor(sqrt(3)), atol=1e-7, rtol=0.0)


if __name__ == "__main__":
    main()
