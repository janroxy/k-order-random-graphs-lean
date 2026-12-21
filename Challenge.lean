module

public import Mathlib

public section

/-!
# Advertised statements

The exact finite results of G. Rossi, *k-Order Random Graphs: Interactions among Edge
Subsets via Möbius Inversion and Symmetry Orbits*, stated for an arbitrary finite ground
set `E`. In the paper `E` is the edge set of the complete graph `K_n`, so every statement
applies there directly. Section and theorem numbers refer to the paper.
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The Möbius inversion of a set function on the Boolean lattice of subsets of `E`
(the paper's Section 2.2): `mobius f T = ∑_{R ⊆ T} (-1)^{|T| - |R|} f R`. -/
@[expose] def mobius (f : Finset E → ℝ) (T : Finset E) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * f R

/-- `f` has order at most `k`: its Möbius inversion vanishes on every subset with more
than `k` elements (the paper's Section 3.1). -/
@[expose] def HasOrderAtMost (f : Finset E → ℝ) (k : ℕ) : Prop :=
  ∀ T : Finset E, k < T.card → mobius f T = 0

/-- The partition function `Z_f = ∑_S exp(-f S)`. -/
@[expose] noncomputable def partitionFunction (f : Finset E → ℝ) : ℝ :=
  ∑ S : Finset E, Real.exp (-f S)

/-- The Gibbs measure of `f` (the paper's Definition 2.1): `P_f(S) = exp(-f S) / Z_f`. -/
@[expose] noncomputable def gibbs (f : Finset E → ℝ) (S : Finset E) : ℝ :=
  Real.exp (-f S) / partitionFunction f

/-- The image of a subset under a permutation of `E`. -/
@[expose] def permSet (σ : Equiv.Perm E) (S : Finset E) : Finset E :=
  S.map σ.toEmbedding

/-- `f` is invariant under a group `G` of permutations of `E`. With `E` the edges of `K_n`,
`G = ⊤` is full edge-exchangeability and the image of `S_n` is vertex symmetry. -/
@[expose] def IsInvariant (G : Subgroup (Equiv.Perm E)) (f : Finset E → ℝ) : Prop :=
  ∀ σ ∈ G, ∀ S : Finset E, f (permSet σ S) = f S

/-- Submodularity in lattice form: `f (A ∪ B) + f (A ∩ B) ≤ f A + f B`. -/
@[expose] def IsSubmodular (f : Finset E → ℝ) : Prop :=
  ∀ A B : Finset E, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- The elements that come before `e` in the ordering `σ`. -/
@[expose] def predecessors (σ : E ≃ Fin (Fintype.card E)) (e : E) : Finset E :=
  univ.filter fun x => σ x < σ e

/-- The Shapley value of `e` in the game `f`: the average, over all `|E|!` orderings of `E`,
of the marginal contribution of `e` to the set of its predecessors. -/
@[expose] noncomputable def shapley (f : Finset E → ℝ) (e : E) : ℝ :=
  ((Fintype.card E).factorial : ℝ)⁻¹ *
    ∑ σ : E ≃ Fin (Fintype.card E),
      (f (insert e (predecessors σ e)) - f (predecessors σ e))

/-- The set function `S ↦ φ |S|` determined by a function of the cardinality. -/
@[expose] def ofCard (φ : ℕ → ℝ) (S : Finset E) : ℝ :=
  φ S.card

/-- The total probability of the subsets of size `s` (the mixing weight `w(s)`). -/
@[expose] noncomputable def sizeWeight (f : Finset E → ℝ) (s : ℕ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset E => S.card = s), gibbs f S

/-- The expectation of `g(S)` under the Gibbs measure of `f`. -/
@[expose] noncomputable def expect (f : Finset E → ℝ) (g : Finset E → ℝ) : ℝ :=
  ∑ S : Finset E, gibbs f S * g S

/-! ## Möbius inversion and Gibbs measures (Section 2) -/

/-- Möbius inversion: every set function is the sum of its Möbius coefficients over subsets. -/
theorem mobius_inversion (f : Finset E → ℝ) (S : Finset E) :
    f S = ∑ T ∈ S.powerset, mobius f T := by
  sorry

/-- The Möbius coefficients are the only coefficients with that property. -/
theorem mobius_unique (f μ : Finset E → ℝ) (h : ∀ S, f S = ∑ T ∈ S.powerset, μ T) :
    μ = mobius f := by
  sorry

/-- Every probability law with full support is the Gibbs measure of exactly one
normalized set function (Section 2.3). -/
theorem gibbs_representation (P : Finset E → ℝ) (hpos : ∀ S, 0 < P S)
    (hsum : ∑ S : Finset E, P S = 1) :
    ∃! f : Finset E → ℝ, f ∅ = 0 ∧ ∀ S, gibbs f S = P S := by
  sorry

/-- Order at most one is exactly edge independence (Proposition 2.2), with edge
probabilities `p e = (1 + exp (μ {e}))⁻¹`. -/
theorem hasOrderAtMost_one_iff_independent (f : Finset E → ℝ) (hf : f ∅ = 0) :
    HasOrderAtMost f 1 ↔
      ∀ S : Finset E, gibbs f S =
        ∏ e : E, if e ∈ S then (1 + Real.exp (mobius f {e}))⁻¹
                 else 1 - (1 + Real.exp (mobius f {e}))⁻¹ := by
  sorry

/-- Erdős–Rényi as a Gibbs measure (Proposition 2.2): with `θ = log((1 - p)/p)`, the
modular function `S ↦ θ |S|` gives `P(S) = p^|S| (1 - p)^(m - |S|)`. -/
theorem gibbs_erdosRenyi (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (S : Finset E) :
    gibbs (fun T : Finset E => Real.log ((1 - p) / p) * T.card) S =
      p ^ S.card * (1 - p) ^ (Fintype.card E - S.card) := by
  sorry

/-- Independent edges force order at most one (Proposition 2.2, converse in its plain
form): if the Gibbs measure of `f` is a product of Bernoulli laws with any parameters
`p e`, then `f` has order at most one and `p e = (1 + exp (μ {e}))⁻¹`. -/
theorem hasOrderAtMost_one_of_independent (f : Finset E → ℝ) (p : E → ℝ)
    (h : ∀ S : Finset E, gibbs f S = ∏ e : E, if e ∈ S then p e else 1 - p e) :
    HasOrderAtMost f 1 ∧ ∀ e, p e = (1 + Real.exp (mobius f {e}))⁻¹ := by
  sorry

/-! ## Symmetry (Section 3) -/

/-- A set function is `G`-invariant if and only if its Möbius inversion is (Lemma 3.2). -/
theorem isInvariant_iff_mobius (G : Subgroup (Equiv.Perm E)) (f : Finset E → ℝ) :
    IsInvariant G f ↔ IsInvariant G (mobius f) := by
  sorry

/-- Full edge-exchangeability means dependence on the cardinality only (Theorem 3.8). -/
theorem isInvariant_top_iff (f : Finset E → ℝ) :
    IsInvariant ⊤ f ↔ ∃ φ : ℕ → ℝ, ∀ S, f S = φ S.card := by
  sorry

/-- Edge-exchangeable collapse (Lemma 3.7): the Möbius coefficients depend only on `|T|`,
and an edge-exchangeable function of order at most `k` is `∑_j μ_j C(|S|, j)`. -/
theorem edgeExchangeable_collapse (f : Finset E → ℝ) (hf : IsInvariant ⊤ f) (k : ℕ)
    (hk : HasOrderAtMost f k) :
    ∃ μ : ℕ → ℝ, (∀ T, mobius f T = μ T.card) ∧
      ∀ S, f S = ∑ j ∈ range (k + 1), μ j * (S.card.choose j : ℝ) := by
  sorry

/-- Dimension of the fully edge-symmetric class (Lemma 3.7): for `k ≤ m`, the normalized
`S_E`-invariant functions of order at most `k` are exactly the span of the `k` functions
`S ↦ C(|S|, j)`, `j = 1, …, k`, and that span has dimension `k`. -/
theorem edgeSymmetric_dimension (k : ℕ) (hk : k ≤ Fintype.card E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin k =>
        ofCard (E := E) fun s => (s.choose ((j : ℕ) + 1) : ℝ))) = k ∧
    ∀ f : Finset E → ℝ, (f ∅ = 0 ∧ IsInvariant ⊤ f ∧ HasOrderAtMost f k) ↔
      f ∈ Submodule.span ℝ (Set.range fun j : Fin k =>
        ofCard (E := E) fun s => (s.choose ((j : ℕ) + 1) : ℝ)) := by
  sorry

/-- Submodularity of `f` is exactly the FKG lattice condition for its Gibbs measure
(Theorem 3.11, first part). -/
theorem isSubmodular_iff_fkgLattice (f : Finset E → ℝ) :
    IsSubmodular f ↔
      ∀ A B : Finset E, gibbs f A * gibbs f B ≤ gibbs f (A ∪ B) * gibbs f (A ∩ B) := by
  sorry

/-- Positive association of increasing events under a submodular energy (Theorem 3.11). -/
theorem fkg_positive_association (f : Finset E → ℝ) (hf : IsSubmodular f)
    (𝒜 ℬ : Finset (Finset E)) (h𝒜 : IsUpperSet (𝒜 : Set (Finset E)))
    (hℬ : IsUpperSet (ℬ : Set (Finset E))) :
    (∑ S ∈ 𝒜, gibbs f S) * (∑ S ∈ ℬ, gibbs f S) ≤ ∑ S ∈ 𝒜 ∩ ℬ, gibbs f S := by
  sorry

/-- The symmetric submodularity criterion (Proposition 3.10), with `m = |E|`:
`S ↦ ∑_{j ≤ k} μ_j C(|S|, j)` is submodular iff `∑_{j=2}^k μ_j C(s, j-2) ≤ 0`
for `s = 0, …, m - 2`. -/
theorem isSubmodular_symmetric_iff (μ : ℕ → ℝ) (k : ℕ) :
    IsSubmodular (ofCard (E := E) fun s => ∑ j ∈ range (k + 1), μ j * (s.choose j : ℝ)) ↔
      ∀ s : ℕ, s + 2 ≤ Fintype.card E →
        ∑ j ∈ Icc 2 k, μ j * (s.choose (j - 2) : ℝ) ≤ 0 := by
  sorry

/-! ## Shapley values (Section 5) -/

/-- The Shapley value of `e` is `∑_{T ∋ e} μ(T) / |T|` (Theorem 5.3). -/
theorem shapley_eq_sum_mobius (f : Finset E → ℝ) (hf : f ∅ = 0) (e : E) :
    shapley f e = ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T), mobius f T / (T.card : ℝ) := by
  sorry

/-! ## Edge-exchangeable models and conditional odds (Section 6) -/

/-- Mixture representation (Theorem 6.1): for `f = φ(|S|)`, the probability of size `s`
is `C(m, s) exp(-φ s) / ∑_t C(m, t) exp(-φ t)`, and every subset of size `s` has the same
probability, so that the law given `|S| = s` is uniform. -/
theorem mixture_representation (φ : ℕ → ℝ) (s : ℕ) (hs : s ≤ Fintype.card E) :
    sizeWeight (ofCard (E := E) φ) s =
        ((Fintype.card E).choose s : ℝ) * Real.exp (-φ s) /
          ∑ t ∈ range (Fintype.card E + 1), ((Fintype.card E).choose t : ℝ) * Real.exp (-φ t) ∧
      ∀ S : Finset E, S.card = s →
        gibbs (ofCard φ) S = sizeWeight (ofCard (E := E) φ) s / ((Fintype.card E).choose s : ℝ) := by
  sorry

/-- Characterization of fully edge-symmetric laws (Theorem 6.2): a full-support law is
`S_E`-invariant if and only if it is a mixture of the uniform laws on subsets of each size,
`P(S) = w(|S|) / C(m, |S|)`. -/
theorem isInvariant_top_iff_mixture (P : Finset E → ℝ) (hpos : ∀ S, 0 < P S) :
    IsInvariant ⊤ P ↔
      ∃ w : ℕ → ℝ, ∀ S : Finset E, P S = w S.card / ((Fintype.card E).choose S.card : ℝ) := by
  sorry

/-- The energy of a mixture (Theorem 6.2): for weights `w(0), …, w(m) > 0` summing to one,
the mixture `P(S) = w(|S|) / C(m, |S|)` is the Gibbs measure of
`φ(s) = log w(0) - log (w(s) / C(m, s))`. -/
theorem gibbs_of_mixture (w : ℕ → ℝ) (hw : ∀ s ≤ Fintype.card E, 0 < w s)
    (hsum : ∑ s ∈ range (Fintype.card E + 1), w s = 1) (S : Finset E) :
    gibbs (ofCard (E := E) fun s =>
        Real.log (w 0) - Real.log (w s / ((Fintype.card E).choose s : ℝ))) S =
      w S.card / ((Fintype.card E).choose S.card : ℝ) := by
  sorry

/-- The Möbius coefficients of `S ↦ φ |S|` are the forward differences of `φ` at `0`
(Theorem 6.2). -/
theorem mobius_ofCard (φ : ℕ → ℝ) (T : Finset E) :
    mobius (ofCard φ) T =
      ∑ i ∈ range (T.card + 1), (-1 : ℝ) ^ (T.card - i) * (T.card.choose i : ℝ) * φ i := by
  sorry

/-- An edge-exchangeable function has order at most `k` iff it is a polynomial of degree
at most `k` in the cardinality (Theorem 6.2). -/
theorem hasOrderAtMost_ofCard_iff (φ : ℕ → ℝ) (k : ℕ) :
    HasOrderAtMost (ofCard (E := E) φ) k ↔
      ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧ ∀ s ≤ Fintype.card E, φ s = q.eval (s : ℝ) := by
  sorry

/-- Edge marginals of a fully edge-symmetric model (Proposition 6.3, item 3): every edge is
present with probability `p̄ = E|S| / m`. -/
theorem edge_marginal (φ : ℕ → ℝ) (e : E) :
    expect (ofCard (E := E) φ) (fun S => if e ∈ S then 1 else 0) =
      expect (ofCard (E := E) φ) (fun S => (S.card : ℝ)) / Fintype.card E := by
  sorry

/-- The edge covariance identity (Proposition 6.3, item 3): for distinct `e, e'`,
`Cov = (Var|S| - m p̄ (1 - p̄)) / (m (m - 1))` with `p̄ = E|S| / m`. -/
theorem edge_covariance (φ : ℕ → ℝ) (e e' : E) (hne : e ≠ e') :
    let f : Finset E → ℝ := ofCard φ
    let m : ℝ := Fintype.card E
    let mean : ℝ := expect f fun S => (S.card : ℝ)
    let var : ℝ := expect f (fun S => (S.card : ℝ) ^ 2) - mean ^ 2
    let pbar : ℝ := mean / m
    expect f (fun S => if e ∈ S ∧ e' ∈ S then 1 else 0) - pbar ^ 2 =
      (var - m * pbar * (1 - pbar)) / (m * (m - 1)) := by
  sorry

/-- Conditional edge odds (Theorem 6.10): adding `e ∉ S` multiplies the probability by
`exp(-∑_{R ⊆ S} μ(R ∪ {e}))`. -/
theorem conditional_odds (f : Finset E → ℝ) (e : E) (S : Finset E) (he : e ∉ S) :
    gibbs f (insert e S) / gibbs f S =
      Real.exp (-∑ R ∈ S.powerset, mobius f (insert e R)) := by
  sorry

end KOrderRandomGraphs
