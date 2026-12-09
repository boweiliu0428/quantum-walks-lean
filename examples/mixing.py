"""Check the rank-two family from the seed and the connection-set recursion.

Requires Python 3.10+ and NumPy. Dense checks also use SymPy.
The residue certificates, seed characteristic polynomial, and seed rho are exact.
"""
import argparse
from fractions import Fraction

import numpy as np


def initial_sets():
    masks = [0x2DC4D3C4, 0x74846E20, 0xD6FD49F9]
    return tuple(np.array([(mask >> i) & 1 for i in range(32)], dtype=np.int64)
                 for mask in masks)


def enlarge(sets, j):
    s, t, r = sets
    positions = np.arange(len(s), dtype=np.int64)
    q = np.zeros_like(positions)
    for i in [0, 2, *range(5, 2 * j - 1, 2)]:
        q ^= ((positions >> i) & (positions >> (i + 1))) & 1
    z = (positions >> 4) & 1
    f0, f1 = 1 - q, 1 - (q ^ z)
    empty = np.zeros_like(q)
    return (np.concatenate((s, f0, f1, empty)),
            np.concatenate((t, f0, f1, empty)),
            np.concatenate((r, f1, f0, empty)))


def walsh(values):
    """Unnormalized real character transform in binary index order."""
    out = values.copy()
    width = 1
    while width < len(out):
        pairs = out.reshape(-1, 2 * width)
        left = pairs[:, :width].copy()
        right = pairs[:, width:].copy()
        pairs[:, :width] = left + right
        pairs[:, width:] = left - right
        width *= 2
    return out


def check_dense(sets, a, c, b, rho, symbolic):
    import sympy as sp

    s, t, r = sets
    n = len(s)
    x = np.arange(n)
    offsets = x[:, None] ^ x[None, :]
    adj = np.block([[s[offsets], r[offsets]], [r[offsets], t[offsets]]])
    assert np.array_equal(adj, adj.T) and not adj.diagonal().any()
    layers = np.repeat([1, -1], n)
    expected = (1 + rho * np.outer(layers, layers)) / (2 * n)
    _, vectors = np.linalg.eigh(adj)
    squared = vectors ** 2
    mixing = squared @ squared.T
    err = np.max(np.abs(mixing - expected))
    assert err < 1e-9
    assert np.count_nonzero(np.linalg.eigvalsh(mixing) > 1e-8) == 2
    print(f"  Full adjacency diagonalization: rank 2, max entry error {err:.3g}")
    if symbolic:
        x = sp.Symbol("x")
        factors = sp.Poly(1, x)
        for i, k, v in zip(a.tolist(), c.tolist(), b.tolist()):
            factors *= sp.Poly((x - i) * (x - k) - v * v, x)
        actual = sp.Poly(sp.Matrix(adj).charpoly(x).as_expr(), x)
        assert actual == factors and actual.gcd(actual.diff()).degree() == 0
        print("  Exact characteristic polynomial from the adjacency matrix: square-free, matches.")


def verify(last_j, dense_through):
    sets = initial_sets()
    previous = None
    for j in range(3, last_j + 1):
        s, t, r = sets
        assert len(s) == 2 ** (2*j-1) and s[0] == t[0] == 0 and r[0] == 1
        # At the seed these five offsets span the old coordinates. Each lift
        # retains them and adds a unit vector for each new coordinate.
        assert all(s[idx] for idx in (2, 6, 7, 8, 18))
        span = {0}
        for idx in (2, 6, 7, 8, 18):
            span |= {v ^ idx for v in span}
        assert len(span) == 32 and all(s[1 << i] for i in range(5, 2*j-1))
        a, c, b = map(walsh, sets)
        trace = a + c
        delta = (a - c) ** 2 + 4 * b ** 2
        assert np.all(a % 2 == 1) and np.all(c % 2 == 0) and np.all(b % 2 == 1)
        assert np.all(delta % 8 == 5) and a[0] - c[0] == 3
        mt, md = 2**(j+1), 2**(j+3)
        tags = (trace % mt) * md + (delta % md)
        assert len(np.unique(tags)) == len(s)
        if previous is not None:
            old_trace, old_delta = previous
            assert np.all((trace - np.tile(old_trace, 4)) % (mt//2) == mt//4)
            assert np.all((delta - np.tile(old_delta, 4)) % (md//2) == md//4)
        rho = np.mean((a - c) ** 2 / delta)
        print(f"j={j:2}, vertices={2*len(s):8,}, distinct tags={len(s):8,}, rho={rho:.10f}")
        if j == 3:
            for tr in sorted(set(trace % mt)):
                print(f"  t = {tr:2} mod 16: {sorted((delta[trace % mt == tr] % md).tolist())}")
            ratio = sum((Fraction(int(d)**2, int(v)) for d, v in zip(a-c, delta)),
                        Fraction()) / len(s)
            print(f"  Exact rho = {ratio}")
        if 2 * len(s) <= dense_through:
            check_dense(sets, a, c, b, rho, symbolic=(j == 3))
        if j < last_j:
            previous = trace, delta
            sets = enlarge(sets, j)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last-j", type=int, choices=range(3, 12), default=10)
    parser.add_argument("--dense-through", type=int, choices=[0, 64, 256, 1024], default=1024)
    args = parser.parse_args()
    verify(args.last_j, args.dense_through)
