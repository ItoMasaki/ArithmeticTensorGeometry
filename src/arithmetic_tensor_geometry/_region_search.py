"""Find a candidate distribution for one region of the cut simplex."""

from fractions import Fraction

from .joint import _Matrix, _Weights, _normalize, _powers, _search


def region_candidate(rows: _Matrix, vertices: tuple[_Weights, ...], steps: int) -> _Weights:
    """Use a mixture of the region's vertices to propose Gibbs probabilities."""
    if steps and all(abs(x) < 1 << 900 for row in rows for x in row):
        # Each vertex replaces one pure cut as a row of the minimax problem.
        payoffs = tuple(
            tuple(float(sum(w * x for w, x in zip(v, col))) for col in zip(*rows))
            for v in vertices
        )
        weights, _ = _search(payoffs, steps)
    else:
        weights = (Fraction(1, len(vertices)),) * len(vertices)

    # Recompute the scores from the original integers before exponentiation.
    q = tuple(sum(w * x for w, x in zip(weights, col)) for col in zip(*vertices))
    scores = [sum(w * x for w, x in zip(q, col)) for col in zip(*rows)]
    return _normalize(_powers(scores))
