module

public import Mathlib

public section

/-!
# Advertised statements

The exact finite results of G. Rossi, *k-Order Random Graphs: Interactions among Edge
Subsets via Möbius Inversion and Symmetry Orbits*, stated for an arbitrary finite ground
set `E`. In the paper `E` is the edge set of the complete graph `K_n`, so every statement
applies there directly. Section and theorem numbers refer to Version 2 of the paper.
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
`G = ⊤` is full edge symmetry and the image of `S_n` is vertex symmetry. -/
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

open Classical in
/-- The orbit of a subset `T` under a group `G` of permutations of `E`. -/
@[expose] noncomputable def orbit (G : Subgroup (Equiv.Perm E)) (T : Finset E) :
    Finset (Finset E) :=
  univ.filter fun T' => ∃ σ ∈ G, permSet σ T = T'

/-- The `G`-orbits of the subsets of `E` with between `1` and `k` elements (the paper's
`Ω_1(G) ∪ ⋯ ∪ Ω_k(G)`). -/
@[expose] noncomputable def orbitsUpTo (G : Subgroup (Equiv.Perm E)) (k : ℕ) :
    Finset (Finset (Finset E)) :=
  (univ.filter fun T : Finset E => 1 ≤ T.card ∧ T.card ≤ k).image (orbit G)

/-- The orbit count `N_O(S)`: the number of members of `O` contained in `S`. -/
@[expose] def orbitCount (O : Finset (Finset E)) (S : Finset E) : ℝ :=
  ((O.filter fun T => T ⊆ S).card : ℝ)

/-- The multilinear extension of `f` (the paper's Definition 5.1): the expected value of
`f(S)` when each `e` is in `S` independently with probability `x e`. -/
@[expose] noncomputable def multilinearExt (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ S : Finset E, ((∏ e ∈ S, x e) * ∏ e ∈ univ \ S, (1 - x e)) * f S

/-- The partial derivative of `F` in the coordinate `e` at the point `x`. -/
@[expose] noncomputable def partialDeriv (e : E) (F : (E → ℝ) → ℝ) (x : E → ℝ) : ℝ :=
  deriv (fun t => F (Function.update x e t)) (x e)

/-- The mean-field free energy (the paper's Section 4.2):
`Φ(x) = F(x) + ∑_e (x_e log x_e + (1 - x_e) log (1 - x_e))`, with `F` the multilinear
extension of `f`. -/
@[expose] noncomputable def freeEnergy (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  multilinearExt f x - ∑ e, (Real.negMulLog (x e) + Real.negMulLog (1 - x e))

/-- The mean-field map `G(x)_e = ℓ(-∂F/∂x_e (x))`, with `ℓ(t) = (1 + e^{-t})⁻¹`
(the paper's Proposition 4.3). -/
@[expose] noncomputable def meanFieldMap (f : Finset E → ℝ) (x : E → ℝ) : E → ℝ :=
  fun e => (1 + Real.exp (partialDeriv e (multilinearExt f) x))⁻¹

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

/-- Dimension of an invariant model class (Proposition 3.3): the normalized `G`-invariant
functions of order at most `k` are exactly the linear combinations `∑_O μ_O N_O` of the orbit
counts, over the `G`-orbits `O` of subsets with `1` to `k` elements, and these orbit counts
are linearly independent, so the class has dimension equal to the number of such orbits. -/
theorem invariant_dimension (G : Subgroup (Equiv.Perm E)) (k : ℕ) :
    (∀ f : Finset E → ℝ, (f ∅ = 0 ∧ IsInvariant G f ∧ HasOrderAtMost f k) ↔
      f ∈ Submodule.span ℝ
        (Set.range fun O : orbitsUpTo G k => orbitCount (O : Finset (Finset E)))) ∧
    Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun O : orbitsUpTo G k => orbitCount (O : Finset (Finset E)))) =
      (orbitsUpTo G k).card := by
  sorry

/-- Nested groups give nested model classes (Proposition 3.3, last part): a function invariant
under `G'` is invariant under every subgroup `G ≤ G'`. -/
theorem isInvariant_of_le {G G' : Subgroup (Equiv.Perm E)} (h : G ≤ G') (f : Finset E → ℝ)
    (hf : IsInvariant G' f) : IsInvariant G f := by
  sorry

/-- Full edge symmetry means dependence on the cardinality only (Theorem 3.8). -/
theorem isInvariant_top_iff (f : Finset E → ℝ) :
    IsInvariant ⊤ f ↔ ∃ φ : ℕ → ℝ, ∀ S, f S = φ S.card := by
  sorry

/-- Fully edge-symmetric support collapse (Lemma 3.7): the Möbius coefficients depend only on
`|T|`, and a fully edge-symmetric function of order at most `k` is `∑_j μ_j C(|S|, j)`. -/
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

/-! ## Maximum entropy and the mean-field free energy (Section 4) -/

/-- Maximum entropy (Theorem 4.1, first part): if `f` has order at most `k`, then among all
probability distributions with the same marginals `P(T ⊆ S)` as `P_f` for `1 ≤ |T| ≤ k`, the
Gibbs measure `P_f` has the largest entropy, and it is the only one with that entropy. -/
theorem maxEntropy_gibbs (f : Finset E → ℝ) (k : ℕ) (hf : HasOrderAtMost f k)
    (P : Finset E → ℝ) (hP0 : ∀ S, 0 ≤ P S) (hP1 : ∑ S, P S = 1)
    (hmarg : ∀ T : Finset E, 1 ≤ T.card → T.card ≤ k →
      ∑ S ∈ univ.filter (fun S => T ⊆ S), P S =
        ∑ S ∈ univ.filter (fun S => T ⊆ S), gibbs f S) :
    ∑ S, Real.negMulLog (P S) ≤ ∑ S, Real.negMulLog (gibbs f S) ∧
      (∑ S, Real.negMulLog (P S) = ∑ S, Real.negMulLog (gibbs f S) → P = gibbs f) := by
  sorry

/-- Maximum entropy (Theorem 4.1, second part): whenever a strictly positive distribution has
the prescribed marginals for `1 ≤ |T| ≤ k`, some Gibbs measure of order at most `k` has the
same marginals, so by the first part it is the maximum-entropy distribution. -/
theorem maxEntropy_exists (k : ℕ) (P : Finset E → ℝ) (hpos : ∀ S, 0 < P S)
    (hsum : ∑ S, P S = 1) :
    ∃ f : Finset E → ℝ, HasOrderAtMost f k ∧ ∀ T : Finset E, 1 ≤ T.card → T.card ≤ k →
      ∑ S ∈ univ.filter (fun S => T ⊆ S), gibbs f S =
        ∑ S ∈ univ.filter (fun S => T ⊆ S), P S := by
  sorry

/-- Curvature of the mean-field free energy (Theorem 4.2), for `m = |E| ≤ n² / 2`: if
`|μ(T)| ≤ C / n^{2(|T| - 1)}` whenever `|T| ≥ 2`, then the Hessian of the multilinear
extension has spectral norm at most `C' = (√e / 2) C` on `[0,1]^E`; if moreover `C < 4`,
the Hessian of the free energy is at least `(4 - C') I` on `(0,1)^E` and the free energy has
a unique minimizer on `[0,1]^E`, which lies in `(0,1)^E`. -/
theorem meanField_convexity (f : Finset E → ℝ) (n : ℕ) (hn : 2 * Fintype.card E ≤ n ^ 2)
    (C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ T : Finset E, 2 ≤ T.card → |mobius f T| ≤ C / (n : ℝ) ^ (2 * (T.card - 1))) :
    (∀ x : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) → ∀ v : E → ℝ,
      |∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (multilinearExt f)) x * v e'| ≤
        Real.sqrt (Real.exp 1) / 2 * C * ∑ e, v e ^ 2) ∧
    (C < 4 →
      (∀ x : E → ℝ, (∀ e, 0 < x e ∧ x e < 1) → ∀ v : E → ℝ,
        (4 - Real.sqrt (Real.exp 1) / 2 * C) * ∑ e, v e ^ 2 ≤
          ∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (freeEnergy f)) x * v e') ∧
      ∃ x : E → ℝ, (∀ e, 0 < x e ∧ x e < 1) ∧
        (∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → freeEnergy f x ≤ freeEnergy f y) ∧
        ∀ z : E → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
          (∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → freeEnergy f z ≤ freeEnergy f y) →
            z = x) := by
  sorry

/-- The interaction constant as a row sum (Section 4.2): for each `e`,
`∑_{e' ≠ e} A_{e,e'} = ∑_{T ∋ e} (|T| - 1) |μ(T)|`, where
`A_{e,e'} = ∑_{T ⊇ {e, e'}} |μ(T)|`. -/
theorem sum_interaction (f : Finset E → ℝ) (e : E) :
    ∑ e' ∈ univ.erase e, ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T| =
      ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| := by
  sorry

/-- Weak coupling, mean field (Proposition 4.3, item 1): if every row sum
`∑_{T ∋ e} (|T| - 1) |μ(T)|` is at most `K < 4`, then the Hessian of the multilinear extension
has spectral norm at most `K` on `[0,1]^E`, the Hessian of the free energy is at least
`(4 - K) I` on `(0,1)^E`, the mean-field map is a `K/4`-contraction of `[0,1]^E` in the sup
norm, and the unique minimizer of the free energy on `[0,1]^E` is the unique fixed point of
the mean-field map there. -/
theorem dobrushin_meanField (f : Finset E → ℝ) (K : ℝ)
    (hK : ∀ e, ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| ≤ K)
    (hK4 : K < 4) :
    (∀ x : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) → ∀ v : E → ℝ,
      |∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (multilinearExt f)) x * v e'| ≤
        K * ∑ e, v e ^ 2) ∧
    (∀ x : E → ℝ, (∀ e, 0 < x e ∧ x e < 1) → ∀ v : E → ℝ,
      (4 - K) * ∑ e, v e ^ 2 ≤
        ∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (freeEnergy f)) x * v e') ∧
    (∀ x y : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) → (∀ e, 0 ≤ y e ∧ y e ≤ 1) →
      ‖meanFieldMap f x - meanFieldMap f y‖ ≤ K / 4 * ‖x - y‖) ∧
    ∃ x : E → ℝ, (∀ e, 0 < x e ∧ x e < 1) ∧
      (∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → freeEnergy f x ≤ freeEnergy f y) ∧
      (∀ z : E → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
        (∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → freeEnergy f z ≤ freeEnergy f y) →
          z = x) ∧
      meanFieldMap f x = x ∧
      ∀ z : E → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → meanFieldMap f z = z → z = x := by
  sorry

/-- Weak coupling, Dobrushin condition (Proposition 4.3, item 2): changing the state of
`e' ≠ e` changes the conditional probability of `e` given the other edges by at most
`A_{e,e'} / 4`, where `A_{e,e'} = ∑_{T ⊇ {e, e'}} |μ(T)|`. -/
theorem dobrushin_condition (f : Finset E → ℝ) {e e' : E} (hne : e ≠ e') (R : Finset E)
    (he : e ∉ R) (he' : e' ∉ R) :
    |gibbs f (insert e (insert e' R)) /
        (gibbs f (insert e (insert e' R)) + gibbs f (insert e' R)) -
      gibbs f (insert e R) / (gibbs f (insert e R) + gibbs f R)| ≤
      (∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T|) / 4 := by
  sorry

/-- Explicit interaction constant (Corollary 4.4, item 1), for `m = |E| ≤ n² / 2`: if
`|μ(T)| ≤ C / n^{2(|T| - 1)}` whenever `|T| ≥ 2`, then every row sum
`∑_{T ∋ e} (|T| - 1) |μ(T)|` is at most `(√e / 2) C`. -/
theorem interaction_le (f : Finset E → ℝ) (n : ℕ) (hn : 2 * Fintype.card E ≤ n ^ 2)
    (C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ T : Finset E, 2 ≤ T.card → |mobius f T| ≤ C / (n : ℝ) ^ (2 * (T.card - 1)))
    (e : E) :
    ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| ≤
      Real.sqrt (Real.exp 1) / 2 * C := by
  sorry

/-! ## Multilinear extensions and Shapley values (Section 5) -/

/-- The Shapley value of `e` is `∑_{T ∋ e} μ(T) / |T|` (Theorem 5.3). -/
theorem shapley_eq_sum_mobius (f : Finset E → ℝ) (hf : f ∅ = 0) (e : E) :
    shapley f e = ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T), mobius f T / (T.card : ℝ) := by
  sorry

/-- Shapley value under a transitive symmetry (Corollary 5.4, first part): if `f` is
normalized and invariant under a group that acts transitively on `E`, as `S_E` and the
vertex-induced group do, then every element receives the same value `f(E) / |E|`. -/
theorem shapley_of_transitive (G : Subgroup (Equiv.Perm E))
    (hG : ∀ e e' : E, ∃ σ ∈ G, σ e = e') (f : Finset E → ℝ) (hf : IsInvariant G f)
    (h0 : f ∅ = 0) (e : E) :
    shapley f e = f univ / Fintype.card E := by
  sorry

/-- Shapley value under full symmetry (Corollary 5.4, second part): if `μ(T) = μ_{|T|}`, then
`φ_e(f) = ∑_{j ≥ 1} (μ_j / j) C(m - 1, j - 1)`. -/
theorem shapley_symmetric (f : Finset E → ℝ) (μ : ℕ → ℝ) (hμ : ∀ T, mobius f T = μ T.card)
    (e : E) :
    shapley f e = ∑ j ∈ Icc 1 (Fintype.card E),
      μ j / j * ((Fintype.card E - 1).choose (j - 1) : ℝ) := by
  sorry

/-- The multilinear extension in Möbius form (Section 5.1):
`F(x) = ∑_T μ(T) ∏_{e ∈ T} x_e`. -/
theorem multilinearExt_eq_sum_mobius (f : Finset E → ℝ) (x : E → ℝ) :
    multilinearExt f x = ∑ T : Finset E, mobius f T * ∏ e ∈ T, x e := by
  sorry

/-- Hessian structure (Proposition 5.5, general part): the diagonal of the Hessian of the
multilinear extension vanishes, and its off-diagonal entries are
`∂²F/∂x_e ∂x_{e'} = ∑_{T ⊇ {e, e'}} μ(T) ∏_{g ∈ T \ {e, e'}} x_g`. -/
theorem hessian_multilinearExt (f : Finset E → ℝ) (x : E → ℝ) (e e' : E) :
    partialDeriv e' (partialDeriv e (multilinearExt f)) x =
      if e = e' then 0 else
        ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), mobius f T * ∏ g ∈ T \ {e, e'}, x g := by
  sorry

/-- Hessian structure (Proposition 5.5, symmetric part): if `μ(T) = μ_{|T|}`, then on the
diagonal `x = p 1` every off-diagonal entry equals
`h(p) = ∑_{j ≥ 2} μ_j C(m - 2, j - 2) p^{j - 2}`. -/
theorem hessian_multilinearExt_symmetric (f : Finset E → ℝ) (μ : ℕ → ℝ)
    (hμ : ∀ T, mobius f T = μ T.card) (p : ℝ) {e e' : E} (hne : e ≠ e') :
    partialDeriv e' (partialDeriv e (multilinearExt f)) (fun _ => p) =
      ∑ j ∈ Icc 2 (Fintype.card E),
        μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2) := by
  sorry

/-- Spectral curvature decomposition (Theorem 5.6): if `μ(T) = μ_{|T|}`, then at `x = p 1`
the Hessian has the eigenvector `1` with eigenvalue `(m - 1) h(p)`, and every zero-sum
vector is an eigenvector with eigenvalue `-h(p)`. -/
theorem spectral_curvature (f : Finset E → ℝ) (μ : ℕ → ℝ) (hμ : ∀ T, mobius f T = μ T.card)
    (p : ℝ) (e : E) (v : E → ℝ) :
    ∑ e', partialDeriv e' (partialDeriv e (multilinearExt f)) (fun _ => p) =
        ((Fintype.card E : ℝ) - 1) * ∑ j ∈ Icc 2 (Fintype.card E),
          μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2) ∧
      (∑ e', v e' = 0 →
        ∑ e', partialDeriv e' (partialDeriv e (multilinearExt f)) (fun _ => p) * v e' =
          -(∑ j ∈ Icc 2 (Fintype.card E),
            μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2)) * v e) := by
  sorry

/-! ## Fully edge-symmetric models and conditional odds (Section 6) -/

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

/-- Exact partition function (Proposition 6.3, item 1): if `μ(T) = μ_{|T|}`, then
`Z_f = ∑_{s=0}^{m} C(m, s) exp(-∑_{j ≤ s} μ_j C(s, j))`, a sum of `m + 1` terms. -/
theorem partitionFunction_symmetric (f : Finset E → ℝ) (μ : ℕ → ℝ)
    (hμ : ∀ T, mobius f T = μ T.card) :
    partitionFunction f = ∑ s ∈ range (Fintype.card E + 1),
      ((Fintype.card E).choose s : ℝ) *
        Real.exp (-∑ j ∈ range (s + 1), μ j * (s.choose j : ℝ)) := by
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

/-- A fully edge-symmetric function has order at most `k` iff it is a polynomial of degree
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

/-- Conditional edge odds (Theorem 6.11): adding `e ∉ S` multiplies the probability by
`exp(-∑_{R ⊆ S} μ(R ∪ {e}))`. -/
theorem conditional_odds (f : Finset E → ℝ) (e : E) (S : Finset E) (he : e ∉ S) :
    gibbs f (insert e S) / gibbs f S =
      Real.exp (-∑ R ∈ S.powerset, mobius f (insert e R)) := by
  sorry

end KOrderRandomGraphs
