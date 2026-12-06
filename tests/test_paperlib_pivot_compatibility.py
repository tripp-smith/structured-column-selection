"""Exact arithmetic check for the rectangular late-tie QR fixture."""

from fractions import Fraction

from structselect.cpqr import matmul, residual_sq, transpose


def test_rectangular_qr_tail_matches_least_index_residuals():
    z = Fraction(0)
    h = Fraction(1, 2)
    a = [[z, z, z, z, Fraction(-1)], [h, h, h, h, z]]
    q = [[Fraction(-1), z], [z, Fraction(1)]]
    identity = [[1, 0], [0, 1]]
    assert matmul(a, transpose(a)) == matmul(transpose(q), q) == identity

    # Deliberately choose a nonsorted suffix after the two greedy pivots.
    order = [4, 0, 3, 1, 2]
    permuted = [[row[j] for j in order] for row in a]
    r = matmul(transpose(q), permuted)
    assert matmul(q, r) == permuted
    assert (r[0][0], r[1][1]) == (1, h)
    assert r[1][0] == 0

    for step in range(2):
        scores = {j: residual_sq(a, order[:step], j) for j in order[step:]}
        for position, j in enumerate(order[step:], start=step):
            assert scores[j] == sum(r[i][position] ** 2 for i in range(step, 2))
        best = max(scores.values())
        assert order[step] == min(j for j in scores if scores[j] == best)
        assert best == r[step][step] ** 2
    assert all(residual_sq(a, order[:2], j) == 0 for j in order)
