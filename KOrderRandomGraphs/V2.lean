module

public import KOrderRandomGraphs.Mixture
public import KOrderRandomGraphs.Shapley
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

/-!
# Additions for Paper 1 v2

Statements that close the fidelity gaps found in the re-check of v1: the Erdős–Rényi form
of Proposition 2.2 and its converse for plain independence, the dimension count of
Lemma 3.7, the characterization of Theorem 6.2, and the edge marginal of Proposition 6.3.
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### Proposition 2.2 -/

theorem gibbs_erdosRenyi' (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (S : Finset E) :
    gibbs (fun T : Finset E => Real.log ((1 - p) / p) * T.card) S =
      p ^ S.card * (1 - p) ^ (Fintype.card E - S.card) := by
  have hf : (fun T : Finset E => Real.log ((1 - p) / p) * T.card) =
      fun T => ∑ e ∈ T, Real.log ((1 - p) / p) := by
    funext T
    rw [sum_const, nsmul_eq_mul]
    ring
  have hpos : 0 < (1 - p) / p := div_pos (by linarith) hp0
  have h1 : 1 + (1 - p) / p = p⁻¹ := by
    rw [add_div' _ _ _ hp0.ne', show (1 : ℝ) * p + (1 - p) = 1 by ring, one_div]
  rw [hf, gibbs_modular]
  simp only [Real.exp_log hpos, h1, inv_inv]
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ S), card_univ]

omit [DecidableEq E] in
/-- Shifting a set function by a constant does not change its Gibbs measure. -/
theorem gibbs_sub_const (f : Finset E → ℝ) (c : ℝ) (S : Finset E) :
    gibbs (fun T => f T - c) S = gibbs f S := by
  have hx : ∀ T, Real.exp (-(f T - c)) = Real.exp c * Real.exp (-f T) := by
    intro T
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [gibbs, partitionFunction, hx]
  rw [← mul_sum, mul_div_mul_left _ _ (Real.exp_pos c).ne']

/-- Shifting a set function by a constant changes only its Möbius coefficient at `∅`. -/
theorem mobius_sub_const (f : Finset E → ℝ) (c : ℝ) (T : Finset E) :
    mobius (fun R => f R - c) T = if T = ∅ then mobius f ∅ - c else mobius f T := by
  have hsum : ∀ S : Finset E, f S - c =
      ∑ R ∈ S.powerset, (if R = ∅ then mobius f ∅ - c else mobius f R) := by
    intro S
    have hpt : ∀ R : Finset E, (if R = ∅ then mobius f ∅ - c else mobius f R) =
        mobius f R - if R = ∅ then c else 0 := by
      intro R
      by_cases hR : R = ∅ <;> simp [hR]
    simp only [hpt, sum_sub_distrib, sum_ite_eq', empty_mem_powerset, ↓reduceIte,
      ← mobius_inversion' f S]
  exact (congrFun (mobius_unique' (fun R => f R - c)
    (fun R => if R = ∅ then mobius f ∅ - c else mobius f R) hsum) T).symm

theorem mobius_singleton (f : Finset E → ℝ) (e : E) : mobius f {e} = f {e} - f ∅ := by
  have := marginal_eq_sum_mobius f e ∅ (Finset.notMem_empty e)
  rw [powerset_empty, sum_singleton, LawfulSingleton.insert_empty_eq] at this
  exact this.symm

theorem hasOrderAtMost_one_of_independent' (f : Finset E → ℝ) (p : E → ℝ)
    (h : ∀ S : Finset E, gibbs f S = ∏ e : E, if e ∈ S then p e else 1 - p e) :
    HasOrderAtMost f 1 ∧ ∀ e, p e = (1 + Real.exp (mobius f {e}))⁻¹ := by
  have hp : ∀ e, p e = (1 + Real.exp (mobius f {e}))⁻¹ := by
    intro e
    have h0 : gibbs f ∅ = (1 - p e) * ∏ x ∈ univ.erase e, (1 - p x) := by
      rw [h ∅, ← mul_prod_erase univ
        (fun x => if x ∈ (∅ : Finset E) then p x else 1 - p x) (mem_univ e)]
      simp only [Finset.notMem_empty, ↓reduceIte]
    have h1 : gibbs f {e} = p e * ∏ x ∈ univ.erase e, (1 - p x) := by
      rw [h {e}, ← mul_prod_erase univ
        (fun x => if x ∈ ({e} : Finset E) then p x else 1 - p x) (mem_univ e),
        ite_eq_left (mem_singleton_self e)]
      congr 1
      refine prod_congr rfl (fun x hx => ?_)
      rw [ite_eq_right (show x ∉ ({e} : Finset E) from
        fun hx' => ne_of_mem_erase hx (mem_singleton.1 hx'))]
    have hne : p e * ∏ x ∈ univ.erase e, (1 - p x) ≠ 0 := by
      rw [← h1]
      exact (gibbs_pos f {e}).ne'
    have hpe : p e ≠ 0 := left_ne_zero_of_mul hne
    have hR0 : ∏ x ∈ univ.erase e, (1 - p x) ≠ 0 := right_ne_zero_of_mul hne
    have hexp : Real.exp (mobius f {e}) = (1 - p e) / p e := by
      rw [mobius_singleton, ← gibbs_div f ∅ {e}, h0, h1, mul_div_mul_right _ _ hR0]
    rw [hexp, add_div' _ _ _ hpe, show (1 : ℝ) * p e + (1 - p e) = 1 by ring, one_div, inv_inv]
  refine ⟨?_, hp⟩
  have hgg : ∀ S, gibbs (fun T => f T - f ∅) S = gibbs f S :=
    fun S => gibbs_sub_const f (f ∅) S
  have hg1 : HasOrderAtMost (fun T => f T - f ∅) 1 := by
    refine (hasOrderAtMost_one_iff_independent' (fun T => f T - f ∅) (sub_self (f ∅))).2
      (fun S => ?_)
    rw [hgg S, h S]
    refine prod_congr rfl (fun e _ => ?_)
    have hme : mobius (fun T => f T - f ∅) {e} = mobius f {e} := by
      rw [mobius_sub_const, ite_eq_right (singleton_ne_empty e)]
    rw [hme, ← hp e]
  intro T hT
  have hT0 : T ≠ ∅ := by
    rintro rfl
    simp at hT
  have := hg1 T hT
  rw [mobius_sub_const, ite_eq_right hT0] at this
  exact this

/-! ### Lemma 3.7: dimension of the fully edge-symmetric class -/

/-- The functions `S ↦ C(|S|, j + 1)`, `j < k`. -/
noncomputable def binomBasis (k : ℕ) (j : Fin k) : Finset E → ℝ :=
  ofCard fun s => (s.choose ((j : ℕ) + 1) : ℝ)

omit [Fintype E] [DecidableEq E] in
theorem sum_binomBasis_apply (k : ℕ) (c : Fin k → ℝ) (S : Finset E) :
    (∑ j, c j • binomBasis (E := E) k j) S = ∑ j, c j * (S.card.choose ((j : ℕ) + 1) : ℝ) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, binomBasis, ofCard]

omit [DecidableEq E] in
theorem binomBasis_linearIndependent (k : ℕ) (hk : k ≤ Fintype.card E) :
    LinearIndependent ℝ (binomBasis (E := E) k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ n : ℕ, ∀ i : Fin k, (i : ℕ) = n → g i = 0 := by
    intro n
    refine Nat.strong_induction_on n (fun n ih => ?_)
    intro i hi
    have hik := i.isLt
    obtain ⟨T, hT⟩ : (powersetCard (n + 1) (univ : Finset E)).Nonempty :=
      powersetCard_nonempty.2 (by rw [card_univ]; omega)
    have hTc : T.card = n + 1 := (mem_powersetCard.1 hT).2
    have hG := congrFun hg T
    rw [sum_binomBasis_apply, Pi.zero_apply, hTc] at hG
    rw [sum_eq_single i] at hG
    · rw [hi, Nat.choose_self, Nat.cast_one, mul_one] at hG
      exact hG
    · intro b _ hbi
      have hbn : (b : ℕ) ≠ n := fun h => hbi (Fin.ext (h.trans hi.symm))
      by_cases hb : (b : ℕ) < n
      · rw [ih b hb b rfl, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · intro hi'
      exact absurd (mem_univ i) hi'
  exact fun i => key i i rfl

/-- The binomial functions span exactly the normalized edge-symmetric functions of order
at most `k`. -/
theorem mem_span_binomBasis_iff (k : ℕ) (f : Finset E → ℝ) :
    (f ∅ = 0 ∧ IsInvariant ⊤ f ∧ HasOrderAtMost f k) ↔
      ∃ c : Fin k → ℝ, ∑ j, c j • binomBasis (E := E) k j = f := by
  constructor
  · rintro ⟨h0, hinv, hord⟩
    obtain ⟨μ, hμT, hμ⟩ := edgeExchangeable_collapse' f hinv k hord
    have hμ0 : μ 0 = 0 := by
      have := hμT ∅
      rw [mobius_empty, h0, card_empty] at this
      exact this.symm
    refine ⟨fun j => μ ((j : ℕ) + 1), funext fun S => ?_⟩
    rw [sum_binomBasis_apply, hμ S, sum_range_succ', hμ0, zero_mul, add_zero]
    exact Fin.sum_univ_eq_sum_range (fun j => μ (j + 1) * (S.card.choose (j + 1) : ℝ)) k
  · rintro ⟨c, rfl⟩
    have hfψ : (∑ j, c j • binomBasis (E := E) k j) =
        ofCard (fun s => ∑ j : Fin k, c j * (s.choose ((j : ℕ) + 1) : ℝ)) := by
      funext S
      exact sum_binomBasis_apply k c S
    rw [hfψ]
    refine ⟨?_, (isInvariant_top_iff' _).2
      ⟨fun s => ∑ j : Fin k, c j * (s.choose ((j : ℕ) + 1) : ℝ), fun S => rfl⟩, ?_⟩
    · show ∑ j : Fin k, c j * (((∅ : Finset E).card).choose ((j : ℕ) + 1) : ℝ) = 0
      rw [card_empty]
      refine sum_eq_zero (fun j _ => ?_)
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < (j : ℕ) + 1), Nat.cast_zero, mul_zero]
    · refine (hasOrderAtMost_ofCard_iff' _ k).2
        ⟨∑ j : Fin k, Polynomial.C (c j / (((j : ℕ) + 1).factorial : ℝ)) *
          descPochhammer ℝ ((j : ℕ) + 1), ?_, fun s _ => ?_⟩
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [descPochhammer_natDegree]
        have := j.isLt
        omega
      · show ∑ j : Fin k, c j * (s.choose ((j : ℕ) + 1) : ℝ) = _
        rw [Polynomial.eval_finsetSum]
        refine sum_congr rfl (fun j _ => ?_)
        have hfac : (((j : ℕ) + 1).factorial : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero _
        rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
          div_mul_cancel₀ _ hfac]

theorem edgeSymmetric_dimension' (k : ℕ) (hk : k ≤ Fintype.card E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin k =>
        ofCard (E := E) fun s => (s.choose ((j : ℕ) + 1) : ℝ))) = k ∧
    ∀ f : Finset E → ℝ, (f ∅ = 0 ∧ IsInvariant ⊤ f ∧ HasOrderAtMost f k) ↔
      f ∈ Submodule.span ℝ (Set.range fun j : Fin k =>
        ofCard (E := E) fun s => (s.choose ((j : ℕ) + 1) : ℝ)) := by
  have hb : (fun j : Fin k => ofCard (E := E) fun s => (s.choose ((j : ℕ) + 1) : ℝ)) =
      binomBasis k := rfl
  rw [hb]
  refine ⟨?_, fun f => ?_⟩
  · rw [finrank_span_eq_card (binomBasis_linearIndependent k hk), Fintype.card_fin]
  · rw [Submodule.mem_span_range_iff_exists_fun]
    exact mem_span_binomBasis_iff k f

/-! ### Theorem 6.2: fully edge-symmetric laws are mixtures of `G(n, M)` -/

theorem isInvariant_top_iff_mixture' (P : Finset E → ℝ) (_hpos : ∀ S, 0 < P S) :
    IsInvariant ⊤ P ↔
      ∃ w : ℕ → ℝ, ∀ S : Finset E, P S = w S.card / ((Fintype.card E).choose S.card : ℝ) := by
  constructor
  · intro hinv
    obtain ⟨φ, hφ⟩ := (isInvariant_top_iff' P).1 hinv
    refine ⟨fun s => φ s * ((Fintype.card E).choose s : ℝ), fun S => ?_⟩
    have hc : ((Fintype.card E).choose S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (card_le_univ S)).ne'
    show P S = φ S.card * ((Fintype.card E).choose S.card : ℝ) /
      ((Fintype.card E).choose S.card : ℝ)
    rw [hφ S, mul_div_cancel_right₀ _ hc]
  · rintro ⟨w, hw⟩
    exact (isInvariant_top_iff' P).2
      ⟨fun s => w s / ((Fintype.card E).choose s : ℝ), hw⟩

theorem gibbs_of_mixture' (w : ℕ → ℝ) (hw : ∀ s ≤ Fintype.card E, 0 < w s)
    (hsum : ∑ s ∈ range (Fintype.card E + 1), w s = 1) (S : Finset E) :
    gibbs (ofCard (E := E) fun s =>
        Real.log (w 0) - Real.log (w s / ((Fintype.card E).choose s : ℝ))) S =
      w S.card / ((Fintype.card E).choose S.card : ℝ) := by
  have hw0 : 0 < w 0 := hw 0 (Nat.zero_le _)
  have hc : ∀ s ≤ Fintype.card E, (0 : ℝ) < ((Fintype.card E).choose s : ℝ) :=
    fun s hs => by exact_mod_cast Nat.choose_pos hs
  have hexp : ∀ s ≤ Fintype.card E,
      Real.exp (-(Real.log (w 0) - Real.log (w s / ((Fintype.card E).choose s : ℝ)))) =
        w s / ((Fintype.card E).choose s : ℝ) / w 0 := by
    intro s hs
    rw [neg_sub, Real.exp_sub, Real.exp_log (div_pos (hw s hs) (hc s hs)), Real.exp_log hw0]
  have hZ : partitionFunction (ofCard (E := E) fun s =>
      Real.log (w 0) - Real.log (w s / ((Fintype.card E).choose s : ℝ))) = 1 / w 0 := by
    rw [partitionFunction_ofCard, ← hsum, sum_div]
    refine sum_congr rfl (fun t ht => ?_)
    have hs : t ≤ Fintype.card E := Nat.lt_succ_iff.mp (mem_range.mp ht)
    simp only [hexp t hs]
    rw [mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ (hc t hs).ne']
  rw [gibbs, hZ]
  simp only [ofCard]
  rw [hexp _ (card_le_univ S), one_div, div_inv_eq_mul, div_mul_cancel₀ _ hw0.ne']

/-! ### Proposition 6.3: edge marginals -/

theorem edge_marginal' (φ : ℕ → ℝ) (e : E) :
    expect (ofCard (E := E) φ) (fun S => if e ∈ S then 1 else 0) =
      expect (ofCard (E := E) φ) (fun S => (S.card : ℝ)) / Fintype.card E := by
  have hm : (Fintype.card E : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨e⟩).ne'
  rw [expect_card φ e, mul_div_cancel_left₀ _ hm]

end KOrderRandomGraphs
