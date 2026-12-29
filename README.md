# The descriptive complexity of roots of measure-preserving transformations

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0, 27 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Paper page](https://ghoulrabbit.github.io/roots-measure-automorphisms/) · [Version 2.0](https://github.com/GhoulRabbit/roots-measure-automorphisms/tree/v2.0) · [Citation](CITATION.cff) · [Original checksums](https://github.com/GhoulRabbit/roots-measure-automorphisms/blob/f5314808b45209d7ee20f30f59d5cd21e78d6083/SHA256SUMS)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/roots-measure-automorphisms/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/roots-measure-automorphisms/tree/f5314808b45209d7ee20f30f59d5cd21e78d6083). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged.

## Composition roots and descriptive complexity

Is the set of measure-preserving transformations with a square root Borel? For every k ≥ 2 the kth powers of Lebesgue-measure automorphisms form a complete analytic set in every nonempty weakly open set. This answers King’s Question (Q1) and proves the conjecture in Tianyuan Problem 43.

For a finite nonempty union of equal-measure towers of height k over ergodic bases, a kth root exists precisely when each conjugacy class of bases occurs a multiple of k times. The local construction matches finitely many test events and adds n background columns made of repeated copies of the prescribed transformation. The perturbation of each test is bounded by k/(k+n).

[King, Question (Q1)](https://www.jonathanking.org/PDF/roots.pdf#page=12) · [Tianyuan, Problem 43 (Riley Thornton)](https://arxiv.org/pdf/2507.03972#page=13) · [Foreman, Rudolph and Weiss, page 1539](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n3-p07-p.pdf#page=11)

## Lean verification

Lean verifies Theorems 1 and 4, Lemma 2 and Proposition 3 in the probability-algebra model. The tree theorem of Foreman, Rudolph and Weiss is an explicit input. King’s generic-roots theorem enters only the comeagreness assertion. Section 5 proves the identification with point transformations modulo null sets on paper. The Lean transfer theorems take a topological group isomorphism as a parameter.

[Statements and reproduction](lean/README.md) · [Source](lean/Roots.lean) · [Lean 4.37.1 verification record](lean/verification-4.37.1.json) · [Lean 4.19.0 log](https://github.com/GhoulRabbit/roots-measure-automorphisms/blob/f5314808b45209d7ee20f30f59d5cd21e78d6083/lean/Roots.log)

The new record covers one source module compiled with Lean and mathlib 4.37.1. All 84 dependency checks use only propext, Classical.choice and Quot.sound. The full reproduction instructions and the external hypotheses are in the statement guide.

## 保测变换的复合根

有保测平方根的自同构构成 Borel 集吗？对每个 k≥2，勒贝格空间保测自同构群的 k 次幂集合在任意非空弱开集内都是完备解析集，因而非 Borel。 这回答了 King 的问题（Q1），并证明了天元问题集第 43 题中的猜想。第二版附概率代数模型的 Lean 证明。第五节在正文中证明与点变换模型的对应。

## Versions and citation

Zirun Nie. *The descriptive complexity of roots of measure-preserving transformations*. Preprint, version 2.0, 27 December 2026. https://github.com/GhoulRabbit/roots-measure-automorphisms/tree/v2.0

[Original publication](https://github.com/GhoulRabbit/roots-measure-automorphisms/tree/ab54970aa861aee371817c679f18eaefcd1dc1ab) · 6 December 2026 · [Version 1.0](https://github.com/GhoulRabbit/roots-measure-automorphisms/tree/v1.0) · [Last pre-revision snapshot](https://github.com/GhoulRabbit/roots-measure-automorphisms/tree/795813733adea04d07dd0863ff29bbcf3dbaef91)

The v1.0 tag was added with the second release to identify the original publication commit. The dates refer to the manuscripts.

## Acknowledgment

I made verification of the main theorems in Lean a priority for this series. I thank Astra, an AI assistant from OpenAI, for developing the reductions, checking the references, writing the formal proofs and preparing the manuscript.
