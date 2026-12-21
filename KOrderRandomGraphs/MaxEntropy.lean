module

public import KOrderRandomGraphs.Stage1
public import Mathlib

public section

/-!
# Stage 1: maximum entropy

Proof of Theorem 4.1: among all distributions with the marginals of a Gibbs measure of order
at most `k` on the subsets `T` with `1 ≤ |T| ≤ k`, that Gibbs measure has the largest entropy
and is the only maximizer; and any strictly positive distribution has the marginals of some
Gibbs measure of order at most `k`. The second part minimizes the convex dual
`θ ↦ log Z(f_θ) + E_P f_θ`, which is coercive because `P` is strictly positive.
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### The Gibbs measure maximizes entropy -/

theorem sum_mul_eq_sum_mobius_marg (P f : Finset E → ℝ) :
    ∑ S, P S * f S = ∑ T, mobius f T * ∑ S ∈ univ.filter (fun S => T ⊆ S), P S := by
  calc ∑ S, P S * f S = ∑ S, ∑ T ∈ S.powerset, P S * mobius f T := by
        refine sum_congr rfl (fun S _ => ?_)
        rw [mobius_inversion' f S, mul_sum]
    _ = ∑ T, ∑ S ∈ univ.filter (fun S => T ⊆ S), P S * mobius f T :=
        sum_comm' (s := (univ : Finset (Finset E))) (t := fun S : Finset E => S.powerset)
          (t' := (univ : Finset (Finset E)))
          (s' := fun T : Finset E => univ.filter (fun S : Finset E => T ⊆ S))
          (f := fun S T => P S * mobius f T) (fun S T => by simp)
    _ = ∑ T, mobius f T * ∑ S ∈ univ.filter (fun S => T ⊆ S), P S := by
        refine sum_congr rfl (fun T _ => ?_)
        rw [mul_sum]
        exact sum_congr rfl (fun S _ => mul_comm _ _)

/-- Two distributions with the same total mass and the same marginals on `1 ≤ |T| ≤ k` give
the same expectation to every set function of order at most `k`. -/
theorem sum_mul_eq_of_marg (f : Finset E → ℝ) (k : ℕ) (hf : HasOrderAtMost f k)
    (P Q : Finset E → ℝ) (hsum : ∑ S, P S = ∑ S, Q S)
    (hmarg : ∀ T : Finset E, 1 ≤ T.card → T.card ≤ k →
      ∑ S ∈ univ.filter (fun S => T ⊆ S), P S = ∑ S ∈ univ.filter (fun S => T ⊆ S), Q S) :
    ∑ S, P S * f S = ∑ S, Q S * f S := by
  rw [sum_mul_eq_sum_mobius_marg P f, sum_mul_eq_sum_mobius_marg Q f]
  refine sum_congr rfl (fun T _ => ?_)
  by_cases hk : k < T.card
  · rw [hf T hk, zero_mul, zero_mul]
  · by_cases h0 : T = ∅
    · rw [h0, filter_true_of_mem (fun S _ => empty_subset S), hsum]
    · rw [hmarg T (one_le_card.2 (nonempty_iff_ne_empty.2 h0)) (not_lt.1 hk)]

theorem negMulLog_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ -p * Real.log q + (q - p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, Real.negMulLog_zero]
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hq h)
    rw [Real.log_div hq.ne' h.ne'] at h1
    have h2 : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left h1 h.le
    have hp' : p ≠ 0 := h.ne'
    have h3 : p * (q / p - 1) = q - p := by
      field_simp
    simp only [Real.negMulLog]
    linarith

theorem negMulLog_lt (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≠ q) :
    Real.negMulLog p < -p * Real.log q + (q - p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, Real.negMulLog_zero]
    linarith
  · have hne : q / p ≠ 1 := by
      intro h'
      rw [div_eq_one_iff_eq h.ne'] at h'
      exact hpq h'.symm
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hq h) hne
    rw [Real.log_div hq.ne' h.ne'] at h1
    have h2 : p * (Real.log q - Real.log p) < p * (q / p - 1) :=
      mul_lt_mul_of_pos_left h1 h
    have hp' : p ≠ 0 := h.ne'
    have h3 : p * (q / p - 1) = q - p := by
      field_simp
    simp only [Real.negMulLog]
    linarith

theorem log_gibbs (f : Finset E → ℝ) (S : Finset E) :
    Real.log (gibbs f S) = -f S - Real.log (partitionFunction f) := by
  unfold gibbs
  rw [Real.log_div (Real.exp_pos _).ne' (partitionFunction_pos f).ne', Real.log_exp]

theorem maxEntropy_gibbs' (f : Finset E → ℝ) (k : ℕ) (hf : HasOrderAtMost f k)
    (P : Finset E → ℝ) (hP0 : ∀ S, 0 ≤ P S) (hP1 : ∑ S, P S = 1)
    (hmarg : ∀ T : Finset E, 1 ≤ T.card → T.card ≤ k →
      ∑ S ∈ univ.filter (fun S => T ⊆ S), P S =
        ∑ S ∈ univ.filter (fun S => T ⊆ S), gibbs f S) :
    ∑ S, Real.negMulLog (P S) ≤ ∑ S, Real.negMulLog (gibbs f S) ∧
      (∑ S, Real.negMulLog (P S) = ∑ S, Real.negMulLog (gibbs f S) → P = gibbs f) := by
  have hG := sum_mul_eq_of_marg f k hf P (gibbs f) (by rw [hP1, sum_gibbs]) hmarg
  have key : ∀ Q : Finset E → ℝ, ∑ S, Q S = 1 →
      ∑ S, (-Q S * Real.log (gibbs f S) + (gibbs f S - Q S)) =
        ∑ S, Q S * f S + Real.log (partitionFunction f) := by
    intro Q hQ
    simp only [log_gibbs]
    rw [sum_add_distrib, sum_sub_distrib, sum_gibbs, hQ, sub_self, add_zero]
    have h1 : ∀ S, -Q S * (-f S - Real.log (partitionFunction f)) =
        Q S * f S + Q S * Real.log (partitionFunction f) := fun S => by ring
    simp only [h1]
    rw [sum_add_distrib, ← sum_mul, hQ, one_mul]
  have hGG : ∑ S, Real.negMulLog (gibbs f S) =
      ∑ S, (-gibbs f S * Real.log (gibbs f S) + (gibbs f S - gibbs f S)) := by
    refine sum_congr rfl (fun S _ => ?_)
    simp only [Real.negMulLog, sub_self, add_zero]
  have hPle : ∑ S, Real.negMulLog (P S) ≤
      ∑ S, (-P S * Real.log (gibbs f S) + (gibbs f S - P S)) :=
    sum_le_sum (fun S _ => negMulLog_le (P S) (gibbs f S) (hP0 S) (gibbs_pos f S))
  have hEq : ∑ S, (-P S * Real.log (gibbs f S) + (gibbs f S - P S)) =
      ∑ S, Real.negMulLog (gibbs f S) := by
    rw [hGG, key P hP1, key (gibbs f) (sum_gibbs f), hG]
  refine ⟨hPle.trans hEq.le, fun h => ?_⟩
  by_contra hne
  obtain ⟨S₀, hS₀⟩ := Function.ne_iff.1 hne
  have hlt : ∑ S, Real.negMulLog (P S) <
      ∑ S, (-P S * Real.log (gibbs f S) + (gibbs f S - P S)) :=
    sum_lt_sum (fun S _ => negMulLog_le (P S) (gibbs f S) (hP0 S) (gibbs_pos f S))
      ⟨S₀, mem_univ _, negMulLog_lt (P S₀) (gibbs f S₀) (hP0 S₀) (gibbs_pos f S₀) hS₀⟩
  linarith

/-! ### Existence: the dual problem -/

/-- Dual variables are indexed by the subsets `T` with `1 ≤ |T| ≤ k`. -/
@[expose] noncomputable def dualExt (k : ℕ)
    (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ) (R : Finset E) : ℝ :=
  if h : 1 ≤ R.card ∧ R.card ≤ k then θ ⟨R, h⟩ else 0

/-- The set function with Möbius inversion `θ` (extended by zero). -/
@[expose] noncomputable def dualFun (k : ℕ)
    (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ) (S : Finset E) : ℝ :=
  ∑ R ∈ S.powerset, dualExt k θ R

/-- The dual objective `log Z(f_θ) + E_P f_θ`. -/
@[expose] noncomputable def dualObj (k : ℕ) (P : Finset E → ℝ)
    (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ) : ℝ :=
  Real.log (partitionFunction (dualFun k θ)) + ∑ S, P S * dualFun k θ S

/-- The indicator of `A ⊆ S`. -/
@[expose] def supInd (A S : Finset E) : ℝ :=
  if A ⊆ S then 1 else 0

theorem mobius_dualFun (k : ℕ) (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ) :
    dualExt k θ = mobius (dualFun k θ) :=
  mobius_unique' _ _ (fun _ => rfl)

theorem dualExt_val (k : ℕ) (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ)
    (T : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k}) : dualExt k θ (T : Finset E) = θ T := by
  unfold dualExt
  exact dite_eq_left T.2

theorem hasOrderAtMost_dualFun (k : ℕ)
    (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ) :
    HasOrderAtMost (dualFun k θ) k := by
  intro R hR
  rw [← mobius_dualFun]
  have hn : ¬(1 ≤ R.card ∧ R.card ≤ k) := by omega
  unfold dualExt
  rw [dite_eq_right hn]

theorem dualFun_empty (k : ℕ) (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ) :
    dualFun k θ ∅ = 0 := by
  unfold dualFun
  rw [powerset_empty, sum_singleton]
  have hn : ¬(1 ≤ (∅ : Finset E).card ∧ (∅ : Finset E).card ≤ k) := by simp
  unfold dualExt
  rw [dite_eq_right hn]

theorem dualExt_perturb (k : ℕ) (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ)
    (T₀ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k}) (t : ℝ) (R : Finset E) :
    dualExt k (fun T => θ T + t * if T = T₀ then 1 else 0) R =
      dualExt k θ R + t * if R = (T₀ : Finset E) then 1 else 0 := by
  unfold dualExt
  by_cases h : 1 ≤ R.card ∧ R.card ≤ k
  · rw [dite_eq_left h, dite_eq_left h]
    beta_reduce
    by_cases hR : R = (T₀ : Finset E)
    · have h' : (⟨R, h⟩ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k}) = T₀ := Subtype.ext hR
      rw [ite_eq_left h', ite_eq_left hR]
    · have h' : (⟨R, h⟩ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k}) ≠ T₀ :=
        fun h'' => hR (congrArg Subtype.val h'')
      rw [ite_eq_right h', ite_eq_right hR]
  · rw [dite_eq_right h, dite_eq_right h]
    have hR : R ≠ (T₀ : Finset E) := by
      intro hR
      apply h
      rw [hR]
      exact T₀.2
    rw [ite_eq_right hR, mul_zero, add_zero]

theorem dualFun_perturb (k : ℕ) (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ)
    (T₀ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k}) (t : ℝ) (S : Finset E) :
    dualFun k (fun T => θ T + t * if T = T₀ then 1 else 0) S =
      dualFun k θ S + t * supInd (T₀ : Finset E) S := by
  unfold dualFun
  simp only [dualExt_perturb]
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq']
  unfold supInd
  by_cases h : (T₀ : Finset E) ⊆ S <;> simp [h]

theorem continuous_dualExt (k : ℕ) (R : Finset E) :
    Continuous (fun θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ => dualExt k θ R) := by
  by_cases h : 1 ≤ R.card ∧ R.card ≤ k
  · have h' : ∀ θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ,
        θ ⟨R, h⟩ = dualExt k θ R := fun θ => by
      unfold dualExt
      rw [dite_eq_left h]
    exact (continuous_apply _).congr h'
  · have h' : ∀ θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ,
        (0 : ℝ) = dualExt k θ R := fun θ => by
      unfold dualExt
      rw [dite_eq_right h]
    exact continuous_const.congr h'

theorem continuous_dualFun (k : ℕ) (S : Finset E) :
    Continuous (fun θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ => dualFun k θ S) :=
  continuous_finsetSum _ (fun R _ => continuous_dualExt k R)

theorem continuous_dualObj (k : ℕ) (P : Finset E → ℝ) :
    Continuous (dualObj (E := E) k P) := by
  have h1 : Continuous (fun θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ =>
      ∑ S, Real.exp (-dualFun k θ S)) :=
    continuous_finsetSum _ (fun S _ => (continuous_dualFun k S).neg.rexp)
  have h2 : Continuous (fun θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ =>
      ∑ S, P S * dualFun k θ S) :=
    continuous_finsetSum _ (fun S _ => continuous_const.mul (continuous_dualFun k S))
  exact (h1.log (fun θ => (partitionFunction_pos (dualFun k θ)).ne')).add h2

theorem abs_mobius_le (f : Finset E → ℝ) (T : Finset E) : |mobius f T| ≤ ∑ R, |f R| := by
  unfold mobius
  calc |∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * f R|
      ≤ ∑ R ∈ T.powerset, |(-1 : ℝ) ^ (T.card - R.card) * f R| := abs_sum_le_sum_abs _ _
    _ = ∑ R ∈ T.powerset, |f R| := by
        refine sum_congr rfl (fun R _ => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ R, |f R| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun R _ _ => abs_nonneg _)

/-- Coercivity, pointwise: `p |f_θ(S)| ≤ log Z(f_θ) + E_P f_θ` when `P ≥ p ≥ 0`. -/
theorem abs_dualFun_le (k : ℕ) (P : Finset E → ℝ) (hsum : ∑ S, P S = 1)
    (hP0 : ∀ S, 0 ≤ P S) (p : ℝ) (hp0 : 0 ≤ p) (hp : ∀ S, p ≤ P S)
    (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ) (S' : Finset E) :
    p * |dualFun k θ S'| ≤ dualObj k P θ := by
  obtain ⟨Smin, -, hmin⟩ := exists_min_image univ (dualFun k θ) univ_nonempty
  have hZ : Real.exp (-dualFun k θ Smin) ≤ partitionFunction (dualFun k θ) := by
    unfold partitionFunction
    exact single_le_sum (f := fun S => Real.exp (-dualFun k θ S))
      (fun S _ => (Real.exp_pos _).le) (mem_univ Smin)
  have hlogZ : -dualFun k θ Smin ≤ Real.log (partitionFunction (dualFun k θ)) :=
    calc -dualFun k θ Smin = Real.log (Real.exp (-dualFun k θ Smin)) := (Real.log_exp _).symm
      _ ≤ Real.log (partitionFunction (dualFun k θ)) := Real.log_le_log (Real.exp_pos _) hZ
  have hsum' : ∑ S, P S * (dualFun k θ S - dualFun k θ Smin) =
      ∑ S, P S * dualFun k θ S - dualFun k θ Smin := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have hterm : ∀ S', p * (dualFun k θ S' - dualFun k θ Smin) ≤ dualObj k P θ := by
    intro S'
    have hnn : ∀ S ∈ (univ : Finset (Finset E)),
        0 ≤ P S * (dualFun k θ S - dualFun k θ Smin) :=
      fun S _ => mul_nonneg (hP0 S) (sub_nonneg.2 (hmin S (mem_univ S)))
    have h1 : P S' * (dualFun k θ S' - dualFun k θ Smin) ≤
        ∑ S, P S * (dualFun k θ S - dualFun k θ Smin) := single_le_sum hnn (mem_univ S')
    have h2 : p * (dualFun k θ S' - dualFun k θ Smin) ≤
        P S' * (dualFun k θ S' - dualFun k θ Smin) :=
      mul_le_mul_of_nonneg_right (hp S') (sub_nonneg.2 (hmin S' (mem_univ S')))
    unfold dualObj
    linarith
  have hm0 : dualFun k θ Smin ≤ 0 := by
    have h := hmin ∅ (mem_univ _)
    rwa [dualFun_empty] at h
  have hA := hterm S'
  have hB := hterm ∅
  rw [dualFun_empty] at hB
  rcases abs_cases (dualFun k θ S') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [mul_nonneg hp0 (neg_nonneg.2 hm0)]
  · linarith [mul_nonneg hp0 (sub_nonneg.2 (hmin S' (mem_univ _)))]

theorem exists_dual_min (k : ℕ) (P : Finset E → ℝ) (hpos : ∀ S, 0 < P S)
    (hsum : ∑ S, P S = 1) :
    ∃ θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ,
      ∀ θ', dualObj k P θ ≤ dualObj k P θ' := by
  obtain ⟨S₁, -, hS₁⟩ := exists_min_image univ P univ_nonempty
  have hp := hpos S₁
  have hP0 : ∀ S, 0 ≤ P S := fun S => (hpos S).le
  have hpS : ∀ S, P S₁ ≤ P S := fun S => hS₁ S (mem_univ S)
  have hN : (0 : ℝ) < (Fintype.card (Finset E) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hcoer : ∀ θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ,
      P S₁ / (Fintype.card (Finset E) : ℝ) * ‖θ‖ ≤ dualObj k P θ := by
    intro θ
    have hL0 : 0 ≤ dualObj k P θ := by
      have h1 := abs_dualFun_le k P hsum hP0 (P S₁) hp.le hpS θ ∅
      have h2 := mul_nonneg hp.le (abs_nonneg (dualFun k θ ∅))
      linarith
    have hR : ∀ R, |dualFun k θ R| ≤ dualObj k P θ / P S₁ := by
      intro R
      rw [le_div_iff₀ hp]
      have h1 := abs_dualFun_le k P hsum hP0 (P S₁) hp.le hpS θ R
      linarith
    have hbound : ‖θ‖ ≤ (Fintype.card (Finset E) : ℝ) * (dualObj k P θ / P S₁) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hN.le (div_nonneg hL0 hp.le))).2
        (fun T => ?_)
      rw [Real.norm_eq_abs, ← dualExt_val k θ T, mobius_dualFun]
      calc |mobius (dualFun k θ) (T : Finset E)| ≤ ∑ R, |dualFun k θ R| := abs_mobius_le _ _
        _ ≤ ∑ _R : Finset E, dualObj k P θ / P S₁ := sum_le_sum (fun R _ => hR R)
        _ = (Fintype.card (Finset E) : ℝ) * (dualObj k P θ / P S₁) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
    calc P S₁ / (Fintype.card (Finset E) : ℝ) * ‖θ‖
        ≤ P S₁ / (Fintype.card (Finset E) : ℝ) *
            ((Fintype.card (Finset E) : ℝ) * (dualObj k P θ / P S₁)) :=
          mul_le_mul_of_nonneg_left hbound (div_pos hp hN).le
      _ = dualObj k P θ := by
          have hp' : P S₁ ≠ 0 := hp.ne'
          have hN' : (Fintype.card (Finset E) : ℝ) ≠ 0 := hN.ne'
          field_simp
  exact (continuous_dualObj k P).exists_forall_le
    (Filter.tendsto_atTop_mono hcoer (tendsto_norm_cocompact_atTop.const_mul_atTop (div_pos hp hN)))

theorem hasDerivAt_logSumExp (a c : Finset E → ℝ) :
    HasDerivAt (fun t => Real.log (∑ S, Real.exp (-(a S + t * c S))))
      ((∑ S, Real.exp (-(a S + 0 * c S)) * -c S) / ∑ S, Real.exp (-(a S + 0 * c S))) 0 := by
  have h1 : HasDerivAt (fun t => ∑ S, Real.exp (-(a S + t * c S)))
      (∑ S, Real.exp (-(a S + 0 * c S)) * -c S) 0 :=
    HasDerivAt.fun_sum (fun S _ => ((hasDerivAt_mul_const (c S)).const_add (a S)).fun_neg.exp)
  have hZ : 0 < ∑ S, Real.exp (-(a S + 0 * c S)) :=
    sum_pos (fun S _ => Real.exp_pos _) univ_nonempty
  exact h1.log hZ.ne'

theorem hasDerivAt_linear (P a c : Finset E → ℝ) :
    HasDerivAt (fun t => ∑ S, P S * (a S + t * c S)) (∑ S, P S * c S) 0 :=
  HasDerivAt.fun_sum (fun S _ => ((hasDerivAt_mul_const (c S)).const_add (a S)).const_mul (P S))

/-- At a minimizer of the dual objective, the Gibbs measure of `f_θ` has the marginals of `P`. -/
theorem marginal_of_min (k : ℕ) (P : Finset E → ℝ)
    (θ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k} → ℝ)
    (hθ : ∀ θ', dualObj k P θ ≤ dualObj k P θ')
    (T₀ : {T : Finset E // 1 ≤ T.card ∧ T.card ≤ k}) :
    ∑ S ∈ univ.filter (fun S => (T₀ : Finset E) ⊆ S), gibbs (dualFun k θ) S =
      ∑ S ∈ univ.filter (fun S => (T₀ : Finset E) ⊆ S), P S := by
  have hpert : ∀ t : ℝ, dualObj k P (fun T => θ T + t * if T = T₀ then 1 else 0) =
      Real.log (∑ S, Real.exp (-(dualFun k θ S + t * supInd (T₀ : Finset E) S))) +
        ∑ S, P S * (dualFun k θ S + t * supInd (T₀ : Finset E) S) := by
    intro t
    simp only [dualObj, partitionFunction, dualFun_perturb]
  have hd0 := (hasDerivAt_logSumExp (dualFun k θ) (supInd (T₀ : Finset E))).fun_add
    (hasDerivAt_linear P (dualFun k θ) (supInd (T₀ : Finset E)))
  have hd := hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall hpert)
  have h0 : (fun T => θ T + (0 : ℝ) * if T = T₀ then 1 else 0) = θ :=
    funext (fun T => by simp)
  have hg0 : dualObj k P (fun T => θ T + (0 : ℝ) * if T = T₀ then 1 else 0) = dualObj k P θ :=
    congrArg (dualObj k P) h0
  have hmin : IsLocalMin
      (fun t : ℝ => dualObj k P (fun T => θ T + t * if T = T₀ then 1 else 0)) 0 :=
    Filter.Eventually.of_forall (fun t => hg0.trans_le (hθ _))
  have hz := hmin.hasDerivAt_eq_zero hd
  simp only [zero_mul, add_zero] at hz
  have hA : ∑ S, Real.exp (-dualFun k θ S) * -supInd (T₀ : Finset E) S =
      -∑ S ∈ univ.filter (fun S => (T₀ : Finset E) ⊆ S), Real.exp (-dualFun k θ S) := by
    rw [sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl (fun S _ => ?_)
    unfold supInd
    split_ifs <;> ring
  have hB : ∑ S, P S * supInd (T₀ : Finset E) S =
      ∑ S ∈ univ.filter (fun S => (T₀ : Finset E) ⊆ S), P S := by
    rw [sum_filter]
    refine sum_congr rfl (fun S _ => ?_)
    unfold supInd
    split_ifs <;> ring
  have hG : ∑ S ∈ univ.filter (fun S => (T₀ : Finset E) ⊆ S), gibbs (dualFun k θ) S =
      (∑ S ∈ univ.filter (fun S => (T₀ : Finset E) ⊆ S), Real.exp (-dualFun k θ S)) /
        ∑ S, Real.exp (-dualFun k θ S) := by
    rw [sum_div]
    rfl
  rw [hA, hB, neg_div] at hz
  rw [hG]
  linarith

theorem maxEntropy_exists' (k : ℕ) (P : Finset E → ℝ) (hpos : ∀ S, 0 < P S)
    (hsum : ∑ S, P S = 1) :
    ∃ f : Finset E → ℝ, HasOrderAtMost f k ∧ ∀ T : Finset E, 1 ≤ T.card → T.card ≤ k →
      ∑ S ∈ univ.filter (fun S => T ⊆ S), gibbs f S =
        ∑ S ∈ univ.filter (fun S => T ⊆ S), P S := by
  obtain ⟨θ, hθ⟩ := exists_dual_min k P hpos hsum
  exact ⟨dualFun k θ, hasOrderAtMost_dualFun k θ,
    fun T h1 h2 => marginal_of_min k P θ hθ ⟨T, h1, h2⟩⟩

end KOrderRandomGraphs
