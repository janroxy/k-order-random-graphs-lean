module

public import KOrderRandomGraphs

public section

/-!
# Proved solution

Proofs are added here theorem by theorem. Comparator checks every declaration against
`Challenge.lean`.
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ## Möbius inversion and Gibbs measures (Section 2) -/

/-- Möbius inversion: every set function is the sum of its Möbius coefficients over subsets. -/
theorem mobius_inversion (f : Finset E → ℝ) (S : Finset E) :
    f S = ∑ T ∈ S.powerset, mobius f T := by
  apply mobius_inversion' <;> assumption

/-- The Möbius coefficients are the only coefficients with that property. -/
theorem mobius_unique (f μ : Finset E → ℝ) (h : ∀ S, f S = ∑ T ∈ S.powerset, μ T) :
    μ = mobius f := by
  apply mobius_unique' <;> assumption

/-- Every probability law with full support is the Gibbs measure of exactly one
normalized set function (Section 2.3). -/
theorem gibbs_representation (P : Finset E → ℝ) (hpos : ∀ S, 0 < P S)
    (hsum : ∑ S : Finset E, P S = 1) :
    ∃! f : Finset E → ℝ, f ∅ = 0 ∧ ∀ S, gibbs f S = P S := by
  apply gibbs_representation' <;> assumption

/-- Order at most one is exactly edge independence (Proposition 2.2), with edge
probabilities `p e = (1 + exp (μ {e}))⁻¹`. -/
theorem hasOrderAtMost_one_iff_independent (f : Finset E → ℝ) (hf : f ∅ = 0) :
    HasOrderAtMost f 1 ↔
      ∀ S : Finset E, gibbs f S =
        ∏ e : E, if e ∈ S then (1 + Real.exp (mobius f {e}))⁻¹
                 else 1 - (1 + Real.exp (mobius f {e}))⁻¹ := by
  apply hasOrderAtMost_one_iff_independent' <;> assumption

/-! ## Symmetry (Section 3) -/

/-- A set function is `G`-invariant if and only if its Möbius inversion is (Lemma 3.2). -/
theorem isInvariant_iff_mobius (G : Subgroup (Equiv.Perm E)) (f : Finset E → ℝ) :
    IsInvariant G f ↔ IsInvariant G (mobius f) := by
  apply isInvariant_iff_mobius' <;> assumption

/-- Full edge-exchangeability means dependence on the cardinality only (Theorem 3.8). -/
theorem isInvariant_top_iff (f : Finset E → ℝ) :
    IsInvariant ⊤ f ↔ ∃ φ : ℕ → ℝ, ∀ S, f S = φ S.card := by
  apply isInvariant_top_iff' <;> assumption

/-- Edge-exchangeable collapse (Lemma 3.7): the Möbius coefficients depend only on `|T|`,
and an edge-exchangeable function of order at most `k` is `∑_j μ_j C(|S|, j)`. -/
theorem edgeExchangeable_collapse (f : Finset E → ℝ) (hf : IsInvariant ⊤ f) (k : ℕ)
    (hk : HasOrderAtMost f k) :
    ∃ μ : ℕ → ℝ, (∀ T, mobius f T = μ T.card) ∧
      ∀ S, f S = ∑ j ∈ range (k + 1), μ j * (S.card.choose j : ℝ) := by
  apply edgeExchangeable_collapse' <;> assumption

/-- Submodularity of `f` is exactly the FKG lattice condition for its Gibbs measure
(Theorem 3.11, first part). -/
theorem isSubmodular_iff_fkgLattice (f : Finset E → ℝ) :
    IsSubmodular f ↔
      ∀ A B : Finset E, gibbs f A * gibbs f B ≤ gibbs f (A ∪ B) * gibbs f (A ∩ B) := by
  apply isSubmodular_iff_fkgLattice' <;> assumption

/-- Positive association of increasing events under a submodular energy (Theorem 3.11). -/
theorem fkg_positive_association (f : Finset E → ℝ) (hf : IsSubmodular f)
    (𝒜 ℬ : Finset (Finset E)) (h𝒜 : IsUpperSet (𝒜 : Set (Finset E)))
    (hℬ : IsUpperSet (ℬ : Set (Finset E))) :
    (∑ S ∈ 𝒜, gibbs f S) * (∑ S ∈ ℬ, gibbs f S) ≤ ∑ S ∈ 𝒜 ∩ ℬ, gibbs f S := by
  apply fkg_positive_association' <;> assumption

/-- The symmetric submodularity criterion (Proposition 3.10), with `m = |E|`:
`S ↦ ∑_{j ≤ k} μ_j C(|S|, j)` is submodular iff `∑_{j=2}^k μ_j C(s, j-2) ≤ 0`
for `s = 0, …, m - 2`. -/
theorem isSubmodular_symmetric_iff (μ : ℕ → ℝ) (k : ℕ) :
    IsSubmodular (ofCard (E := E) fun s => ∑ j ∈ range (k + 1), μ j * (s.choose j : ℝ)) ↔
      ∀ s : ℕ, s + 2 ≤ Fintype.card E →
        ∑ j ∈ Icc 2 k, μ j * (s.choose (j - 2) : ℝ) ≤ 0 := by
  apply isSubmodular_symmetric_iff' <;> assumption

/-! ## Shapley values (Section 5) -/

/-- The Shapley value of `e` is `∑_{T ∋ e} μ(T) / |T|` (Theorem 5.3). -/
theorem shapley_eq_sum_mobius (f : Finset E → ℝ) (hf : f ∅ = 0) (e : E) :
    shapley f e = ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T), mobius f T / (T.card : ℝ) := by
  apply shapley_eq_sum_mobius' <;> assumption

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
  apply mixture_representation' <;> assumption

/-- The Möbius coefficients of `S ↦ φ |S|` are the forward differences of `φ` at `0`
(Theorem 6.2). -/
theorem mobius_ofCard (φ : ℕ → ℝ) (T : Finset E) :
    mobius (ofCard φ) T =
      ∑ i ∈ range (T.card + 1), (-1 : ℝ) ^ (T.card - i) * (T.card.choose i : ℝ) * φ i := by
  apply mobius_ofCard' <;> assumption

/-- An edge-exchangeable function has order at most `k` iff it is a polynomial of degree
at most `k` in the cardinality (Theorem 6.2). -/
theorem hasOrderAtMost_ofCard_iff (φ : ℕ → ℝ) (k : ℕ) :
    HasOrderAtMost (ofCard (E := E) φ) k ↔
      ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧ ∀ s ≤ Fintype.card E, φ s = q.eval (s : ℝ) := by
  apply hasOrderAtMost_ofCard_iff' <;> assumption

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
  apply edge_covariance' <;> assumption

/-- Conditional edge odds (Theorem 6.10): adding `e ∉ S` multiplies the probability by
`exp(-∑_{R ⊆ S} μ(R ∪ {e}))`. -/
theorem conditional_odds (f : Finset E → ℝ) (e : E) (S : Finset E) (he : e ∉ S) :
    gibbs f (insert e S) / gibbs f S =
      Real.exp (-∑ R ∈ S.powerset, mobius f (insert e R)) := by
  apply conditional_odds' <;> assumption

end KOrderRandomGraphs
