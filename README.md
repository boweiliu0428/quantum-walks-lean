# Polynomial-size graphs with perfect state transfer and graphs with rank-two average mixing

**Companion paper.** Bowei Liu (2026). [Read the preprint on Zenodo (DOI 10.5281/zenodo.24995075)](https://doi.org/10.5281/zenodo.24995075).

This archive gives Lean proofs of two problems in the published version of Gabriel Coutinho and Krystal Guo’s [*Selected open problems in continuous-time quantum walks*](https://doi.org/10.1515/spma-2024-0025).

- **Problem 2.2.** For every diameter d ≥ 2, a connected bipartite graph with at most 1600 d⁴ vertices and 8000 d⁶ edges has perfect state transfer between vertices at distance d.
- **Problem 4.1.** For every j ≥ 3, a connected graph on 4ʲ vertices has average mixing matrix of rank two. These orders are distinct, giving infinitely many isomorphism classes. The survey’s earlier arXiv version gives the number 4.1 to another question.

## Reproduce the proofs

Use Lean and Mathlib 4.36.0. The supplied Lake manifest pins all dependencies. From the directory containing `lakefile.toml`, run

```sh
lake build QuantumWalks
lake env lean Audit.lean
```

The statements are in `QuantumWalks/Results.lean`. Their declarations are `QuantumWalks.problem22` and `QuantumWalks.problem41`. Both use the ordinary adjacency matrix of the constructed simple graph. The first checks the full transition column at the transfer time. The second identifies the entrywise time average and computes its real matrix rank. The audit prints the standard axiom dependencies of both results and of the simple-spectrum theorem.

## Check finite examples

The optional scripts reproduce the examples in the paper. The formal proofs are independent of these scripts.

```sh
python examples/transfer.py 32
python examples/transfer.py 5 8 --explicit
python examples/mixing.py --last-j 10 --dense-through 256
```

The first command uses only the Python standard library and selects the smallest admissible power-of-two scale. For diameter 32 it gives scale 16, 241,666 vertices, and 49,721,344 edges. The second builds sparse adjacency matrices and uses NumPy and SciPy. The third uses NumPy and SymPy to check the residue signatures and the 64-vertex seed’s exact characteristic polynomial. It keeps the fifth seed bit distinguished through all extensions, matching the Lean graph.
