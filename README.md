# Erdős Problem #627 — Erdős (1961) Lower Bound for Triangle-Free Chromatic Number (Lean 4)

A Lean 4 formalization of `Erdos627.erdos_627.variants.erdos_1961` from Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d6154d8a3a4fcf1d2befd8ec7baa11692d033e4a/FormalConjectures/ErdosProblems/627.lean) repository (pinned commit `d6154d8a3a4fcf1d2befd8ec7baa11692d033e4a`).

## Statement and Scope

The target theorem in `Challenge.lean` and `Solution.lean` is:

```lean
theorem erdos_627.variants.erdos_1961 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      G.cliqueNum = 2 ∧
        c * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ)
```

- **Quantifier scope**: This is an asymptotic existential statement (`∃ c > 0`, `∀ᶠ n : ℕ in atTop`): there exists a positive constant $c$ such that for all sufficiently large $n \in \mathbb{N}$, there exists a simple graph $G$ on `Fin n` with clique number $\omega(G) = 2$ (triangle-free with at least one edge) and chromatic number $\chi(G) \ge c \sqrt{n} / \log n$.
- **Explicit witness in the proof**: Our proof in `Solution.lean` (`exists_erdos_1961_graph` and `erdos_627.variants.erdos_1961`) establishes the bound with the explicit constant $c = 1/250$ for every $n \ge 100$ satisfying $\log n / \sqrt{n} < 1/400$.
- **Relation to the full conjecture**: This theorem formalizes the classical Erdős (1961) lower bound $\chi(G) \gg \sqrt{n}/\log n$ (which implies $f(n) \gg \sqrt{n}/\log n$ for the maximum of $\chi(G)/\omega(G)$ over $n$-vertex graphs), not the full open Erdős Problem #627 on the existence of $\lim_{n\to\infty} f(n)/(n/\log^2 n)$.

## Proof Outline

We formalize Spencer's (1977) Asymmetric Lovász Local Lemma proof of Erdős's (1961) theorem completely from scratch over finite Bernoulli product spaces, without importing `MeasureTheory`:

1. **Finite Bernoulli Product Space (`bWeight`, `bProb`)**: Defines the product probability measure on `E → Bool` with edge probability $p \in (0, 1)$, proving total probability $1$, additivity on disjoint events, independence of events with disjoint edge supports (`bProb_indep_of_disjoint_support`), and exact probabilities for constant-value cylinder events (`bProb_const_on`).
2. **Finite Asymmetric Lovász Local Lemma (`lovasz_local_lemma`)**: Proves by strong induction on the size of the conditioning set $J$ that if each bad event $A_i$ depends only on edges in `supp i` and satisfies $\Pr[A_i] \le x_i \prod_{j \in \Gamma(i)} (1 - x_j)$, then $\Pr[\bigwedge_i \neg A_i] > 0$, hence an avoiding graph exists.
3. **Spencer's Parameter Choice (`erdos_1961_lll_cond_inl`, `erdos_1961_lll_cond_inr`)**: For $n \ge 100$ with $\log n / \sqrt{n} < 1/400$, sets $p = 1/(10\sqrt{n})$, $k = \lceil 200 \sqrt{n} \log n \rceil$, triangle weight $x = 16 p^3$, and $k$-independent-set weight $y = 1 / (2 \binom{n}{k})$. Verifies both LLL conditions using elementary inequalities (`one_sub_pow_ge`, `one_sub_ge_exp_neg_two`, `count_triangles_intersecting`).
4. **Graph Properties (`erdos_1961_graph_props`)**: The avoiding graph $G$ is triangle-free and has no independent set of size $k < n$, which forces at least one edge (hence $\omega(G) = 2$) and $\chi(G) \cdot k \ge n$ (`chromaticNumber_mul_indep_ge`), yielding $\chi(G) \ge \frac{1}{250}\sqrt{n}/\log n$.

## Mathematical Sources

- **Original theorem**: P. Erdős, *Graph theory and probability. II*, Canadian Journal of Mathematics **13** (1961), 346–352.
- **Proof method formalized**: J. Spencer, *Asymptotic lower bounds for Ramsey functions*, Discrete Mathematics **20** (1977), 69–76, [doi:10.1016/0012-365X(77)90044-9](https://doi.org/10.1016/0012-365X(77)90044-9).
- **Problem catalog**: [Erdős Problems #627](https://www.erdosproblems.com/627) and Google DeepMind's [`FormalConjectures/ErdosProblems/627.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d6154d8a3a4fcf1d2befd8ec7baa11692d033e4a/FormalConjectures/ErdosProblems/627.lean).

## Verification & Toolchain

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib commit**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **`Solution.lean`**: Builds cleanly with 0 errors, 0 warnings, and 0 `sorry`, depending only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`Challenge.lean`**: Retains the declaration-only `sorry` stub required by the Palomar Comparator (`pp.all` 0-diff against `Solution.lean`).

```bash
lake build Challenge Solution
```

## Attribution

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.
