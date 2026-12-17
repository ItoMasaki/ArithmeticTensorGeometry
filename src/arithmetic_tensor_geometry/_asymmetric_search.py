"""Propose planar upper witnesses. Floating point never certifies a bound."""

from fractions import Fraction
from itertools import combinations
from math import cos, hypot, log2, pi, sin


def _vertices(point):
    # Reflect trial steps at the box boundary. The diagonals have lengths
    # z and 1-z and intersect at fractions t and u along their segments.
    z, t, u, angle = (abs((v + 1) % 2 - 1) for v in point)
    x, y = (1-z)*cos(pi*angle), (1-z)*sin(pi*angle)
    return ((-t*z, 0), (-u*x, -u*y), ((1-t)*z, 0), ((1-u)*x, (1-u)*y))


def _simplex(score, start, radius=0.125):
    """Nelder–Mead in four dimensions with a fixed work budget."""
    def evaluate(point):
        return score(point), point

    vertices = [evaluate(start)]
    for i in range(4):
        step = radius if start[i] <= 0.5 else -radius
        vertices.append(evaluate(start[:i] + (start[i] + step,) + start[i+1:]))
    for _ in range(520):
        vertices.sort()
        best, worst = vertices[0], vertices[-1]
        if worst[0] - best[0] <= 1e-13:
            break
        center = tuple(sum(axis)/4 for axis in zip(*(x for _, x in vertices[:-1])))

        def move(scale):
            return evaluate(tuple(c + scale*(c-w) for c, w in zip(center, worst[1])))

        trial = move(1)
        if trial[0] < best[0]:
            vertices[-1] = min(trial, move(2))
        elif trial[0] < vertices[-2][0]:
            vertices[-1] = trial
        else:
            contracted = move(0.5 if trial[0] < worst[0] else -0.5)
            if contracted[0] < min(trial[0], worst[0]):
                vertices[-1] = contracted
            else:
                vertices[1:] = [
                    evaluate(tuple((b+v)/2 for b, v in zip(best[1], x)))
                    for _, x in vertices[1:]
                ]
    return min(vertices)


def planar_candidate(
    d: tuple[int, ...], a: int, b: int
) -> tuple[Fraction, ...] | None:
    """Return rational squared lengths in order 01,02,03,12,13,23 for exact replay."""
    if max(*d, a, b) >= 1 << 900:
        return None

    def score(point):
        (x0, _), (x1, y1), (x2, _), (x3, y3) = _vertices(point)
        sides = (hypot(x0-x1, y1), hypot(x0-x3, y3), hypot(x2-x1, y1), hypot(x2-x3, y3))
        # Crossing diagonals make this cycle the hull, including its flat limits.
        width = sum(sides)/2
        scores = [c*s/width for c, s in zip(d, sides)] + [0, 0]
        peak = max(scores)
        price = peak + log2(sum(2.0**(s-peak) for s in scores))
        return price - (a*(x2-x0) + b*hypot(x1-x3, y1-y3))/width

    # Try a rhombus and both endpoint identifications of the diagonals.
    ratio = a/(a+b) if a+b else 0.5
    starts = ((ratio, 0.5, 0.5, 0.5), (0.5, 0.5, 0.5, 0), (0.5, 0.5, 0.5, 1))
    _, point = min(_simplex(score, start) for start in starts)
    # Restart nearby to refine narrow optima at high capacity.
    _, point = _simplex(score, point, 0.01)
    scale = 1 << 26
    sites = tuple((round(x*scale), round(y*scale)) for x, y in _vertices(point))
    return tuple(Fraction((x-u)**2 + (y-v)**2, scale**2)
                 for (x, y), (u, v) in combinations(sites, 2))
