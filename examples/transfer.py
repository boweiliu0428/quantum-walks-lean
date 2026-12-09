"""Construct and test polynomial-size unit-edge graphs with perfect state transfer.

Run with Python 3.10+. Exact quotient checks need only the standard library.
The --explicit option also needs NumPy and SciPy.
"""
import argparse
from fractions import Fraction
from math import comb, isqrt


def layer(distance, index):
    mass = comb(distance, index)
    if mass <= distance:
        return [1] * mass
    # Return square roots of tile sizes. Bijective base four has digits 1..4.
    roots = []
    root = 1
    while mass:
        quotient, digit_minus_one = divmod(mass - 1, 4)
        roots.extend([root] * (digit_minus_one + 1))
        root *= 2
        mass = quotient
    return roots[::-1]


def overlaps(left, right, forward, backward):
    # All interval lengths here use the same integer coordinate.
    row = col = pos = 0
    row_end = forward * left[0] ** 2
    col_end = backward * right[0] ** 2
    while row < len(left) and col < len(right):
        end = min(row_end, col_end)
        yield row, col, Fraction(end - pos, left[row] * right[col])
        pos = end
        if pos == row_end:
            row += 1
            if row < len(left):
                row_end += forward * left[row] ** 2
        if pos == col_end:
            col += 1
            if col < len(right):
                col_end += backward * right[col] ** 2
    assert row == len(left) and col == len(right)


def construct(distance):
    if distance < 2:
        raise ValueError("Use a distance of at least two. At distance one use K2.")
    layers = [layer(distance, i) for i in range(distance + 1)]
    links = []
    lower = 1
    for i, (left, right) in enumerate(zip(layers, layers[1:])):
        assert sum(x * x for x in left) == comb(distance, i)
        block = list(overlaps(left, right, distance - i, i + 1))
        rows = [Fraction(0)] * len(left)
        cols = [Fraction(0)] * len(right)
        for a, b, weight in block:
            assert weight > 0 and weight.denominator.bit_count() == 1
            rows[a] += weight * right[b]
            cols[b] += weight * left[a]
            if i in (0, distance - 1):
                assert weight == 1
            else:
                lower = max(lower, weight.denominator, -(-weight.numerator // weight.denominator))
        assert rows == [(distance - i) * x for x in left]
        assert cols == [(i + 1) * x for x in right]
        links.append(block)
    scale = 1 << (lower - 1).bit_length()
    assert scale <= 1 << (5 * distance - 1).bit_length()
    width = scale ** 2
    vertices = 2 + width * sum(map(len, layers[1:-1]))
    edges = 0
    for i, block in enumerate(links):
        for _, _, weight in block:
            degree = scale * weight
            assert degree.denominator == 1 and 1 <= degree <= width
            edges += width if i in (0, distance - 1) else width * int(degree)
    return layers, links, scale, vertices, edges


def explicit_test(distance):
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import shortest_path
    from scipy.sparse.linalg import expm_multiply

    layers, links, scale, size, count = construct(distance)
    width = scale ** 2
    starts = []
    offset = 0
    for i, cells in enumerate(layers):
        copies = 1 if i in (0, distance) else width
        starts.append([offset + j * copies for j in range(len(cells))])
        offset += copies * len(cells)
    assert offset == size
    rows, cols = [], []
    for i, block in enumerate(links):
        for a, b, weight in block:
            u, v = starts[i][a], starts[i + 1][b]
            if i == 0:
                rows.extend([u] * width)
                cols.extend(range(v, v + width))
            elif i == distance - 1:
                rows.extend(range(u, u + width))
                cols.extend([v] * width)
            else:
                for shift in range(int(scale * weight)):
                    rows.extend(range(u, u + width))
                    cols.extend(v + (j + shift) % width for j in range(width))
    directed = csr_matrix((np.ones(len(rows), dtype=np.int64), (rows, cols)), shape=(size, size))
    adjacency = directed + directed.T
    assert adjacency.nnz == 2 * count and np.all(adjacency.data == 1)
    assert not adjacency.diagonal().any()
    dist = shortest_path(adjacency, indices=0, unweighted=True)
    assert np.isfinite(dist).all() and dist[-1] == distance
    # Check the intertwining on EVERY individual vertex with integer arithmetic.
    # Column i is scale times the unnormalized mode on physical layer i.
    modes = np.zeros((size, distance + 1), dtype=np.int64)
    for i, cells in enumerate(layers):
        for start, root in zip(starts[i], cells):
            if i in (0, distance):
                modes[start, i] = scale
            else:
                modes[start:start + width, i] = root
    expected = np.zeros_like(modes)
    for i in range(distance + 1):
        if i:
            expected[:, i] += scale * (distance - i + 1) * modes[:, i - 1]
        if i < distance:
            expected[:, i] += scale * (i + 1) * modes[:, i + 1]
    assert np.array_equal(adjacency @ modes, expected)
    initial = np.zeros(size)
    initial[0] = 1
    final = expm_multiply((-1j * np.pi / (2 * scale)) * adjacency, initial)
    final[-1] -= (-1j) ** distance
    error = np.linalg.norm(final)
    assert error < 1e-9
    return error


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distances", type=int, nargs="*", default=[5, 8, 12, 32, 64])
    parser.add_argument("--explicit", action="store_true",
                        help="Also build every edge and evolve the full matrix; use small distances.")
    args = parser.parse_args()
    for d in args.distances:
        _, _, s, n, m = construct(d)
        line = f"d={d:3d}  s={s:4d}  vertices={n:12d}  edges={m:15d}"
        if args.explicit:
            line += f"  state error={explicit_test(d):.3g}"
        print(line, flush=True)
