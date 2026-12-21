# k-Order Random Graphs in Lean

Lean 4 / Mathlib formalization of the exact finite results of

> G. Rossi, *k-Order Random Graphs: Interactions among Edge Subsets via Möbius
> Inversion and Symmetry Orbits*, Version 1, December 2026,
> [doi:10.5281/zenodo.25101146](https://doi.org/10.5281/zenodo.25101146) (paper and code:
> [janroxy/k-order-random-graph](https://github.com/janroxy/k-order-random-graph)).

The Zenodo record archives this formalization together with the paper and its scripts.

The statements are proved for an arbitrary finite ground set `E`; in the paper `E`
is the edge set of the complete graph `K_n`.

## Status

All twenty-two statements are proved, with no `sorry` outside `Challenge.lean`. The
GitHub Actions build and the Comparator check (statements against proofs) pass.

Sixteen statements were part of the v1.0 release. Six more were added in December 2026
after a re-check of v1 against the paper, to cover parts of the cited results that v1
left out: the Erdős–Rényi form of Proposition 2.2 and its converse for any product law,
the dimension count of Lemma 3.7, the characterization of Theorem 6.2, and the edge
marginal of Proposition 6.3 (which the covariance identity uses).

| Paper | Lean declaration |
|---|---|
| Möbius inversion and its uniqueness (Sec. 2.2) | `mobius_inversion`, `mobius_unique` |
| Gibbs representation of full-support laws (Sec. 2.3) | `gibbs_representation` |
| Order one is edge independence, Erdős–Rényi as a Gibbs measure (Prop. 2.2) | `hasOrderAtMost_one_iff_independent`, `gibbs_erdosRenyi`, `hasOrderAtMost_one_of_independent` |
| Invariance of Möbius coefficients (Lemma 3.2) | `isInvariant_iff_mobius` |
| Edge-exchangeable collapse, topological blindness (Lemma 3.7, Thm 3.8) | `edgeExchangeable_collapse`, `isInvariant_top_iff` |
| Dimension `k` of the edge-symmetric class of order at most `k` (Lemma 3.7) | `edgeSymmetric_dimension` |
| Symmetric submodularity criterion (Prop. 3.10) | `isSubmodular_symmetric_iff` |
| Submodularity and FKG (Thm 3.11) | `isSubmodular_iff_fkgLattice`, `fkg_positive_association` |
| Shapley value (Thm 5.3) | `shapley_eq_sum_mobius` |
| Mixture of G(n, M) (Thm 6.1) | `mixture_representation` |
| Characterization by forward differences (Thm 6.2) | `mobius_ofCard`, `hasOrderAtMost_ofCard_iff` |
| Invariant full-support laws are mixtures of G(n, M), and their energy (Thm 6.2) | `isInvariant_top_iff_mixture`, `gibbs_of_mixture` |
| Edge marginal and edge covariance identity (Prop. 6.3) | `edge_marginal`, `edge_covariance` |
| Conditional edge odds (Thm 6.10) | `conditional_odds` |

Not formalized: the asymptotic results of Section 6 (law of large numbers, central
limit theorem, transfer principle), which have full proofs in the paper, and the
orbit counts of Tables 2 and 3, which are certified by exhaustive enumeration
(`code/paper-1/orbit_dimensions.py` in the paper's repository).

## Layout

- `Challenge.lean`: the definitions and statements a reader audits (with `sorry`).
- `Solution.lean`: the same statements with proofs; `lake comparator` checks that
  they match `Challenge.lean` and use only the standard axioms.
- `KOrderRandomGraphs/`: the proof development.
- `formalization.yaml`: provenance and metadata for the
  [Palomar](https://palomar-registry.org/) registry.

Built from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
Registration, once all proofs are complete, goes through
https://submit.palomar-registry.org/.

## Building

```sh
lake exe cache get
lake build
```

## License

Apache License 2.0, see `LICENSE`.
