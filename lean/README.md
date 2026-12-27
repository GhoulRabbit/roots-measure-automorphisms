# Roots of measure-preserving transformations

The file [Roots.lean](Roots.lean) proves the two continuous reductions and the finite-component criterion in *The descriptive complexity of roots of measure-preserving transformations*. It also proves the descriptive-set-theoretic conclusions from the cited inputs below. All the formal names in the table are in the `Roots` namespace.

| Statement | Formal result |
| --- | --- |
| Topology given by the measures of symmetric differences | `weak_tendsto_measure` |
| Polishness of the automorphism group | `group_polish` |
| Ergodicity, recovery of the base and the obstruction to an internal root | `tower_ergodic`, `tower_conjugacy`, `tower_root_coprime` |
| Proposition 3 for every nonempty finite family | `multiplicity_criterion` |
| Theorem 1, with exactly k equal ergodic components | `global_reduction`, `theoremOne`, `global_from_trees` |
| Theorem 4, with target the open subspace itself | `local_reduction`, `theoremFour`, `local_from_trees` |
| Transfer to a topologically isomorphic group of transformations | `spatial_powers`, `spatial_relative_powers` |

## Model and inputs

An element of the probability algebra is a measurable event modulo null symmetric difference. The mass is a strictly increasing modular valuation with endpoint values zero and one. The class `Standard` requires completeness and separability for the symmetric-difference metric and the absence of atoms. The group consists of measure-preserving order automorphisms. The formalization proves the isomorphism theorem for such algebras, including a version respecting any prescribed finite list of matching tests.

The classical identification of point transformations modulo almost-everywhere equality with automorphisms of the Lebesgue probability algebra is external. The last two theorems accept a topological group isomorphism as an explicit argument. The spatial realization of every abstract automorphism, and the construction of the Lebesgue algebra from point sets, are outside the formalization.

The explicit external input `FRWTrees` is part A of the unit-interval restatement of Theorem 7 on page 1539 of [Foreman, Rudolph and Weiss](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n3-p07-p.pdf#page=11), expressed in the probability-algebra model. Its domain consists of trees on the natural numbers with arbitrarily long finite nodes, as in their Section 2.1. We use a continuous map taking a tree to an ergodic transformation conjugate to its inverse exactly for trees with an infinite branch. The map need not be injective. The file proves the continuous reduction to these trees from every analytic subset of Baire space, and obtains `FRW`, the hardness of conjugacy on pairs, from this input. Non-Borelness follows by the closed-set diagonal argument in `separating_analytic`.

The separate external input `King` states [King’s generic-roots theorem](https://doi.org/10.4064/cm-84/85-2-521-547). It is used only for the assertion that squares are comeagre. None of the cited results is introduced as an axiom.

## The local construction

Given a weak neighbourhood of W, fix a finite list of test events and their images under W. The isomorphism in `column_identification` makes every such event constant across the columns. The k coded columns carry the cyclic towers. Each of n further columns consists of k identical copies of W, so it has an explicit kth root. No background column is ergodic when k is at least two. A root must take the exceptional ergodic column to an ergodic column of the same mass. The background is therefore excluded. The resulting perturbation on each test is at most k/(k+n) in the symmetric-difference metric. Choosing n large makes the entire image lie in the given open set.

## Reproduction

Use Lean and a built mathlib checkout at version 4.19.0. The check uses one worker and does not download dependencies. From this directory, run

```sh
python verify.py --mathlib /path/to/mathlib4 --lean /path/to/lean
```

The command compiles a fresh copy of the source in a temporary directory and checks all 84 dependency reports against the three standard Lean axioms. The attached [compiler log](Roots.log) and [verification record](verified.json) can also be checked with `python verify.py --check-log`. This second command validates the saved hashes and recorded dependencies without running the compiler. Use `--record` on a fresh run to regenerate both files.
