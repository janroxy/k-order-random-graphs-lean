module

public import KOrderRandomGraphs.Stage1
public import Mathlib

public section

/-!
# Stage 1: the Hessian, the mean-field free energy and weak coupling

Proofs of Proposition 5.5 and Theorem 5.6 (the Hessian of the multilinear extension), of
Theorem 4.2 (curvature of the mean-field free energy) and of Proposition 4.3, items 1 and 2
(weak coupling: the mean-field contraction, the unique minimizer, and the Dobrushin bound).
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### Polynomials along a coordinate line -/

theorem sum_prod_update {ι : Type*} (s : Finset ι) (c : ι → ℝ) (U : ι → Finset E)
    (x : E → ℝ) (e : E) (t : ℝ) :
    ∑ i ∈ s, c i * ∏ g ∈ U i, Function.update x e t g =
      t * ∑ i ∈ s.filter (fun i => e ∈ U i), c i * ∏ g ∈ U i \ {e}, x g +
        ∑ i ∈ s.filter (fun i => e ∉ U i), c i * ∏ g ∈ U i, x g := by
  rw [mul_sum, ← sum_filter_add_sum_filter_not s (fun i => e ∈ U i)]
  congr 1
  · refine sum_congr rfl (fun i hi => ?_)
    rw [prod_update_of_mem (mem_filter.1 hi).2]
    ring
  · refine sum_congr rfl (fun i hi => ?_)
    rw [prod_update_of_notMem (mem_filter.1 hi).2]

theorem hasDerivAt_sum_prod_update {ι : Type*} (s : Finset ι) (c : ι → ℝ) (U : ι → Finset E)
    (x : E → ℝ) (e : E) (t : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ s, c i * ∏ g ∈ U i, Function.update x e t g)
      (∑ i ∈ s.filter (fun i => e ∈ U i), c i * ∏ g ∈ U i \ {e}, x g) t := by
  have h : (fun t => ∑ i ∈ s, c i * ∏ g ∈ U i, Function.update x e t g) =
      fun t => t * ∑ i ∈ s.filter (fun i => e ∈ U i), c i * ∏ g ∈ U i \ {e}, x g +
        ∑ i ∈ s.filter (fun i => e ∉ U i), c i * ∏ g ∈ U i, x g := by
    funext t
    exact sum_prod_update s c U x e t
  rw [h]
  exact (hasDerivAt_mul_const _).add_const _

theorem partialDeriv_sum_prod {ι : Type*} (s : Finset ι) (c : ι → ℝ) (U : ι → Finset E)
    (e : E) (x : E → ℝ) :
    partialDeriv e (fun y => ∑ i ∈ s, c i * ∏ g ∈ U i, y g) x =
      ∑ i ∈ s.filter (fun i => e ∈ U i), c i * ∏ g ∈ U i \ {e}, x g :=
  (hasDerivAt_sum_prod_update s c U x e (x e)).deriv

/-- The first partial derivatives of the multilinear extension. -/
theorem partialDeriv_multilinearExt (f : Finset E → ℝ) (e : E) :
    partialDeriv e (multilinearExt f) =
      fun x => ∑ T ∈ univ.filter (fun T => e ∈ T), mobius f T * ∏ g ∈ T \ {e}, x g := by
  have h : multilinearExt f = fun y => ∑ T : Finset E, mobius f T * ∏ g ∈ T, y g :=
    funext (multilinearExt_eq_sum_mobius' f)
  funext x
  rw [h]
  exact partialDeriv_sum_prod univ (mobius f) (fun T => T) e x

theorem partialDeriv_multilinearExt_update (f : Finset E → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    partialDeriv e (multilinearExt f) (Function.update x e t) =
      partialDeriv e (multilinearExt f) x := by
  rw [partialDeriv_multilinearExt]
  beta_reduce
  refine sum_congr rfl (fun T _ => ?_)
  rw [prod_update_of_notMem (show e ∉ T \ {e} by simp)]

theorem hasDerivAt_multilinearExt_update (f : Finset E → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    HasDerivAt (fun t => multilinearExt f (Function.update x e t))
      (partialDeriv e (multilinearExt f) x) t := by
  have hF : (fun t => multilinearExt f (Function.update x e t)) =
      fun t => ∑ T : Finset E, mobius f T * ∏ g ∈ T, Function.update x e t g :=
    funext (fun t => multilinearExt_eq_sum_mobius' f _)
  rw [hF, partialDeriv_multilinearExt]
  exact hasDerivAt_sum_prod_update univ (mobius f) (fun T => T) x e t

/-! ### Proposition 5.5 and Theorem 5.6 -/

theorem hessian_multilinearExt' (f : Finset E → ℝ) (x : E → ℝ) (e e' : E) :
    partialDeriv e' (partialDeriv e (multilinearExt f)) x =
      if e = e' then 0 else
        ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), mobius f T * ∏ g ∈ T \ {e, e'}, x g := by
  have h1 := partialDeriv_sum_prod (univ.filter (fun T : Finset E => e ∈ T)) (mobius f)
    (fun T => T \ {e}) e' x
  rw [partialDeriv_multilinearExt, h1, filter_filter]
  beta_reduce
  split_ifs with h
  · subst h
    refine sum_eq_zero (fun T hT => ?_)
    simp at hT
  · have hf : univ.filter (fun T : Finset E => e ∈ T ∧ e' ∈ T \ {e}) =
        univ.filter (fun T => e ∈ T ∧ e' ∈ T) :=
      filter_congr (fun T _ => by simp [mem_sdiff, Ne.symm h])
    rw [hf]
    refine sum_congr rfl (fun T _ => ?_)
    have hs : (T \ {e}) \ {e'} = T \ {e, e'} := by
      ext g
      simp only [mem_sdiff, mem_singleton, mem_insert]
      tauto
    rw [hs]

theorem hessian_multilinearExt_symmetric' (f : Finset E → ℝ) (μ : ℕ → ℝ)
    (hμ : ∀ T, mobius f T = μ T.card) (p : ℝ) {e e' : E} (hne : e ≠ e') :
    partialDeriv e' (partialDeriv e (multilinearExt f)) (fun _ => p) =
      ∑ j ∈ Icc 2 (Fintype.card E),
        μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2) := by
  have h2 : ({e, e'} : Finset E).card = 2 := card_pair_eq_two_iff.2 hne
  have hm : 2 ≤ Fintype.card E := by
    have := card_le_univ ({e, e'} : Finset E)
    rw [h2] at this
    exact this
  rw [hessian_multilinearExt', ite_eq_right hne]
  have hfil : univ.filter (fun T : Finset E => e ∈ T ∧ e' ∈ T) =
      univ.filter (fun T => {e, e'} ⊆ T) := by
    simp only [insert_subset_iff, singleton_subset_iff]
  have hterm : ∀ T ∈ univ.filter (fun T : Finset E => {e, e'} ⊆ T),
      mobius f T * ∏ _g ∈ T \ {e, e'}, p = μ T.card * p ^ (T.card - 2) := by
    intro T hT
    rw [hμ, prod_const, card_sdiff_of_subset (mem_filter.1 hT).2, h2]
  rw [hfil, sum_congr rfl hterm, sum_superset_card {e, e'} (fun j => μ j * p ^ (j - 2)), h2]
  refine sum_nbij' (fun i => 2 + i) (fun j => j - 2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range, mem_Icc] at hi ⊢
    omega
  · intro j hj
    simp only [mem_range, mem_Icc] at hj ⊢
    omega
  · intro i _
    simp
  · intro j hj
    simp only [mem_Icc] at hj
    omega
  · intro i _
    simp only [Nat.add_sub_cancel_left]
    ring

theorem spectral_curvature' (f : Finset E → ℝ) (μ : ℕ → ℝ) (hμ : ∀ T, mobius f T = μ T.card)
    (p : ℝ) (e : E) (v : E → ℝ) :
    ∑ e', partialDeriv e' (partialDeriv e (multilinearExt f)) (fun _ => p) =
        ((Fintype.card E : ℝ) - 1) * ∑ j ∈ Icc 2 (Fintype.card E),
          μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2) ∧
      (∑ e', v e' = 0 →
        ∑ e', partialDeriv e' (partialDeriv e (multilinearExt f)) (fun _ => p) * v e' =
          -(∑ j ∈ Icc 2 (Fintype.card E),
            μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2)) * v e) := by
  have hH : ∀ e', partialDeriv e' (partialDeriv e (multilinearExt f)) (fun _ => p) =
      (∑ j ∈ Icc 2 (Fintype.card E),
        μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2)) -
      if e = e' then ∑ j ∈ Icc 2 (Fintype.card E),
        μ j * ((Fintype.card E - 2).choose (j - 2) : ℝ) * p ^ (j - 2) else 0 := by
    intro e'
    by_cases h : e = e'
    · rw [ite_eq_left h, sub_self, hessian_multilinearExt', ite_eq_left h]
    · rw [ite_eq_right h, sub_zero, hessian_multilinearExt_symmetric' f μ hμ p h]
  simp only [hH]
  constructor
  · rw [sum_sub_distrib, sum_const, card_univ, sum_ite_eq, ite_eq_left (mem_univ e),
      nsmul_eq_mul]
    ring
  · intro hv
    simp only [sub_mul, ite_mul, zero_mul]
    rw [sum_sub_distrib, ← mul_sum, hv, sum_ite_eq, ite_eq_left (mem_univ e)]
    ring

/-! ### The Dobrushin condition (Proposition 4.3, item 2) -/

theorem abs_inv_one_add_exp_sub_le (a b : ℝ) :
    |(1 + Real.exp a)⁻¹ - (1 + Real.exp b)⁻¹| ≤ |a - b| / 4 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => (1 + Real.exp u)⁻¹)
      (-Real.exp u / (1 + Real.exp u) ^ 2) u := by
    intro u
    have h1 : HasDerivAt (fun u => 1 + Real.exp u) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_add 1
    exact h1.inv (by positivity : (1 + Real.exp u) ≠ 0)
  have hb : ∀ u : ℝ, ‖deriv (fun u => (1 + Real.exp u)⁻¹) u‖ ≤ 1 / 4 := by
    intro u
    rw [(hd u).deriv, Real.norm_eq_abs, neg_div, abs_neg]
    have h0 : 0 < Real.exp u := Real.exp_pos u
    have h1 : 0 < (1 + Real.exp u) ^ 2 := by positivity
    rw [abs_of_pos (div_pos h0 h1), div_le_iff₀ h1]
    nlinarith [sq_nonneg (1 - Real.exp u)]
  have := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => (hd u).differentiableAt)
    (fun u _ => hb u) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  beta_reduce at this
  linarith

theorem gibbs_cond (f : Finset E → ℝ) (A B : Finset E) :
    gibbs f A / (gibbs f A + gibbs f B) = (1 + Real.exp (f A - f B))⁻¹ := by
  rw [← gibbs_div f B A, one_add_div (gibbs_pos f A).ne', inv_div]

theorem second_difference (f : Finset E → ℝ) {e e' : E} (hne : e ≠ e') (R : Finset E)
    (he : e ∉ R) (he' : e' ∉ R) :
    |(f (insert e (insert e' R)) - f (insert e' R)) - (f (insert e R) - f R)| ≤
      ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T| := by
  have hsum : ∀ X : Finset E, f X = ∑ T, if T ⊆ X then mobius f T else 0 := by
    intro X
    rw [mobius_inversion' f X, ← sum_filter]
    congr 1
    ext T
    simp [mem_powerset]
  rw [hsum (insert e (insert e' R)), hsum (insert e' R), hsum (insert e R), hsum R,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun T _ => ?_))
  by_cases h1 : e ∈ T
  · by_cases h2 : e' ∈ T
    · have n1 : ¬ T ⊆ insert e' R := fun h => by
        have h3 := h h1
        rw [mem_insert] at h3
        rcases h3 with h3 | h3
        · exact hne h3
        · exact he h3
      have n2 : ¬ T ⊆ insert e R := fun h => by
        have h3 := h h2
        rw [mem_insert] at h3
        rcases h3 with h3 | h3
        · exact hne h3.symm
        · exact he' h3
      have n3 : ¬ T ⊆ R := fun h => he (h h1)
      rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3,
        ite_eq_left (show e ∈ T ∧ e' ∈ T from ⟨h1, h2⟩)]
      split_ifs <;> simp
    · have i1 : T ⊆ insert e (insert e' R) ↔ T ⊆ insert e R := by
        rw [insert_comm, subset_insert_iff_of_notMem h2]
      have i2 : T ⊆ insert e' R ↔ T ⊆ R := subset_insert_iff_of_notMem h2
      rw [ite_eq_right (show ¬(e ∈ T ∧ e' ∈ T) from fun h => h2 h.2)]
      simp only [i1, i2]
      split_ifs <;> simp
  · have i1 : T ⊆ insert e (insert e' R) ↔ T ⊆ insert e' R := subset_insert_iff_of_notMem h1
    have i2 : T ⊆ insert e R ↔ T ⊆ R := subset_insert_iff_of_notMem h1
    rw [ite_eq_right (show ¬(e ∈ T ∧ e' ∈ T) from fun h => h1 h.1)]
    simp only [i1, i2]
    split_ifs <;> simp

theorem dobrushin_condition' (f : Finset E → ℝ) {e e' : E} (hne : e ≠ e') (R : Finset E)
    (he : e ∉ R) (he' : e' ∉ R) :
    |gibbs f (insert e (insert e' R)) /
        (gibbs f (insert e (insert e' R)) + gibbs f (insert e' R)) -
      gibbs f (insert e R) / (gibbs f (insert e R) + gibbs f R)| ≤
      (∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T|) / 4 := by
  rw [gibbs_cond, gibbs_cond]
  refine (abs_inv_one_add_exp_sub_le _ _).trans ?_
  have := second_difference f hne R he he'
  linarith

/-! ### Bounds on the Hessian -/

theorem abs_hessian_le (f : Finset E → ℝ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (e e' : E) :
    |partialDeriv e' (partialDeriv e (multilinearExt f)) x| ≤
      if e = e' then 0 else ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T| := by
  rw [hessian_multilinearExt']
  split_ifs
  · simp
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun T _ => ?_))
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (prod_nonneg (fun g _ => (hx g).1))]
    exact prod_le_one₀ (fun g _ => (hx g).1) (fun g _ => (hx g).2)

theorem abs_quadratic_le {H A : E → E → ℝ} (hHA : ∀ e e', |H e e'| ≤ A e e')
    (hA : ∀ e e', A e e' = A e' e) (v : E → ℝ) :
    |∑ e, ∑ e', v e * H e e' * v e'| ≤ ∑ e, v e ^ 2 * ∑ e', A e e' := by
  calc |∑ e, ∑ e', v e * H e e' * v e'|
      ≤ ∑ e, ∑ e', |v e * H e e' * v e'| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ e, ∑ e', (v e ^ 2 / 2 * A e e' + v e' ^ 2 / 2 * A e' e) := by
        refine sum_le_sum (fun e _ => sum_le_sum (fun e' _ => ?_))
        rw [abs_mul, abs_mul, ← hA e e']
        have h1 : |v e| * |v e'| ≤ (v e ^ 2 + v e' ^ 2) / 2 := by
          have := two_mul_le_add_sq |v e| |v e'|
          rw [sq_abs, sq_abs] at this
          linarith
        have h2 : 0 ≤ A e e' := (abs_nonneg _).trans (hHA e e')
        calc |v e| * |H e e'| * |v e'| = |v e| * |v e'| * |H e e'| := by ring
          _ ≤ (v e ^ 2 + v e' ^ 2) / 2 * A e e' :=
            mul_le_mul h1 (hHA e e') (abs_nonneg _) (by positivity)
          _ = v e ^ 2 / 2 * A e e' + v e' ^ 2 / 2 * A e e' := by ring
    _ = ∑ e, v e ^ 2 * ∑ e', A e e' := by
        have h4 : ∑ e : E, ∑ e' : E, v e' ^ 2 / 2 * A e' e =
            ∑ e : E, ∑ e' : E, v e ^ 2 / 2 * A e e' := sum_comm
        simp only [sum_add_distrib]
        rw [h4, ← sum_add_distrib]
        refine sum_congr rfl (fun e _ => ?_)
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl (fun e' _ => by ring)

theorem rowSum_eq (f : Finset E → ℝ) (e : E) :
    ∑ e', (if e = e' then 0 else
      ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T|) =
      ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| := by
  rw [← sum_erase univ (f := fun e' => if e = e' then 0 else
      ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T|) (a := e) (ite_eq_left rfl),
    ← sum_interaction' f e]
  exact sum_congr rfl (fun e' he' => ite_eq_right (Ne.symm (mem_erase.1 he').1))

theorem abs_quadratic_hessian_le (f : Finset E → ℝ) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (v : E → ℝ) :
    |∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (multilinearExt f)) x * v e'| ≤
      ∑ e, v e ^ 2 *
        ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| := by
  have := abs_quadratic_le
    (H := fun e e' => partialDeriv e' (partialDeriv e (multilinearExt f)) x)
    (A := fun e e' => if e = e' then 0 else
      ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T|)
    (fun e e' => abs_hessian_le f x hx e e')
    (fun e e' => by
      beta_reduce
      by_cases h : e = e'
      · subst h
        rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        exact sum_congr (filter_congr (fun T _ => and_comm)) (fun _ _ => rfl)) v
  refine this.trans (le_of_eq (sum_congr rfl (fun e _ => ?_)))
  rw [rowSum_eq]

theorem row_nonneg (f : Finset E → ℝ) (e : E) :
    0 ≤ ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| := by
  refine sum_nonneg (fun T hT => mul_nonneg ?_ (abs_nonneg _))
  have h1 : (1 : ℝ) ≤ T.card := by exact_mod_cast one_le_card.2 ⟨e, (mem_filter.1 hT).2⟩
  linarith

/-! ### The free energy -/

theorem sum_update_comp (φ : ℝ → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    ∑ g, φ (Function.update x e t g) = φ t + ∑ g ∈ univ \ {e}, φ (x g) := by
  rw [← sum_update_of_mem (mem_univ e) (fun g => φ (x g)) (φ t)]
  refine sum_congr rfl (fun g _ => ?_)
  by_cases h : g = e
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem hasDerivAt_binEnt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun t => Real.negMulLog t + Real.negMulLog (1 - t))
      (Real.log (1 - t) - Real.log t) t := by
  have ha := Real.hasDerivAt_negMulLog h0.ne'
  have hb : HasDerivAt (fun t => Real.negMulLog (1 - t)) ((-Real.log (1 - t) - 1) * (-1)) t :=
    (Real.hasDerivAt_negMulLog (sub_pos.2 h1).ne').comp t ((hasDerivAt_id t).const_sub 1)
  convert ha.add hb using 1
  ring

theorem hasDerivAt_freeEnergy_update (f : Finset E → ℝ) (x : E → ℝ) (e : E) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun t => freeEnergy f (Function.update x e t))
      (partialDeriv e (multilinearExt f) x + Real.log t - Real.log (1 - t)) t := by
  have hF : (fun t => freeEnergy f (Function.update x e t)) =
      fun t => multilinearExt f (Function.update x e t) -
        ((Real.negMulLog t + Real.negMulLog (1 - t)) +
          ∑ g ∈ univ \ {e}, (Real.negMulLog (x g) + Real.negMulLog (1 - x g))) := by
    funext t
    unfold freeEnergy
    rw [sum_update_comp (fun s => Real.negMulLog s + Real.negMulLog (1 - s)) x e t]
  rw [hF]
  have := (hasDerivAt_multilinearExt_update f x e t).sub ((hasDerivAt_binEnt h0 h1).add_const
    (∑ g ∈ univ \ {e}, (Real.negMulLog (x g) + Real.negMulLog (1 - x g))))
  convert this using 1
  ring

theorem partialDeriv_freeEnergy (f : Finset E → ℝ) (x : E → ℝ) (e : E) (h0 : 0 < x e)
    (h1 : x e < 1) :
    partialDeriv e (freeEnergy f) x =
      partialDeriv e (multilinearExt f) x + Real.log (x e) - Real.log (1 - x e) :=
  (hasDerivAt_freeEnergy_update f x e h0 h1).deriv

theorem hessian_freeEnergy_diag (f : Finset E → ℝ) (x : E → ℝ)
    (hx : ∀ e, 0 < x e ∧ x e < 1) (e : E) :
    partialDeriv e (partialDeriv e (freeEnergy f)) x = (x e)⁻¹ + (1 - x e)⁻¹ := by
  have hL : HasDerivAt
      (fun t => partialDeriv e (multilinearExt f) x + Real.log t - Real.log (1 - t))
      ((x e)⁻¹ + (1 - x e)⁻¹) (x e) := by
    have h1 := Real.hasDerivAt_log (hx e).1.ne'
    have h2 : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - x e)) (x e) :=
      ((hasDerivAt_id (x e)).const_sub 1).log (sub_pos.2 (hx e).2).ne'
    convert (h1.const_add (partialDeriv e (multilinearExt f) x)).sub h2 using 1
    ring
  have hEq : (fun t => partialDeriv e (freeEnergy f) (Function.update x e t)) =ᶠ[nhds (x e)]
      fun t => partialDeriv e (multilinearExt f) x + Real.log t - Real.log (1 - t) := by
    filter_upwards [Ioo_mem_nhds (hx e).1 (hx e).2] with t ht
    beta_reduce
    have hu : Function.update x e t e = t := Function.update_self e t x
    rw [partialDeriv_freeEnergy f (Function.update x e t) e (by rw [hu]; exact ht.1)
      (by rw [hu]; exact ht.2), hu, partialDeriv_multilinearExt_update]
  exact (hL.congr_of_eventuallyEq hEq).deriv

theorem hessian_freeEnergy (f : Finset E → ℝ) (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (e e' : E) :
    partialDeriv e' (partialDeriv e (freeEnergy f)) x =
      partialDeriv e' (partialDeriv e (multilinearExt f)) x +
        if e = e' then (x e)⁻¹ + (1 - x e)⁻¹ else 0 := by
  by_cases h : e = e'
  · rw [← h, ite_eq_left rfl, hessian_multilinearExt', ite_eq_left rfl, zero_add,
      hessian_freeEnergy_diag f x hx e]
  · rw [ite_eq_right h, add_zero]
    have hfun : (fun t => partialDeriv e (freeEnergy f) (Function.update x e' t)) =
        fun t => partialDeriv e (multilinearExt f) (Function.update x e' t) +
          (Real.log (x e) - Real.log (1 - x e)) := by
      funext t
      have hu : Function.update x e' t e = x e := Function.update_of_ne h t x
      rw [partialDeriv_freeEnergy f (Function.update x e' t) e (by rw [hu]; exact (hx e).1)
        (by rw [hu]; exact (hx e).2), hu]
      ring
    show deriv (fun t => partialDeriv e (freeEnergy f) (Function.update x e' t)) (x e') =
      deriv (fun t => partialDeriv e (multilinearExt f) (Function.update x e' t)) (x e')
    rw [hfun, deriv_add_const]

theorem quad_freeEnergy (f : Finset E → ℝ) (x : E → ℝ) (hx : ∀ e, 0 < x e ∧ x e < 1)
    (v : E → ℝ) :
    ∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (freeEnergy f)) x * v e' =
      ∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (multilinearExt f)) x * v e' +
        ∑ e, v e ^ 2 * ((x e)⁻¹ + (1 - x e)⁻¹) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun e _ => ?_)
  have h : ∀ e', v e * partialDeriv e' (partialDeriv e (freeEnergy f)) x * v e' =
      v e * partialDeriv e' (partialDeriv e (multilinearExt f)) x * v e' +
        if e = e' then v e ^ 2 * ((x e)⁻¹ + (1 - x e)⁻¹) else 0 := by
    intro e'
    rw [hessian_freeEnergy f x hx]
    split_ifs with h
    · subst h
      ring
    · ring
  rw [sum_congr rfl (fun e' _ => h e'), sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ e)]

theorem four_le_inv_add_inv {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 4 ≤ a⁻¹ + (1 - a)⁻¹ := by
  have hb : 0 < 1 - a := by linarith
  rw [inv_add_inv h0.ne' hb.ne', le_div_iff₀ (mul_pos h0 hb)]
  nlinarith [sq_nonneg (2 * a - 1)]

/-! ### The mean-field map -/

theorem abs_prod_sub_prod_le (U : Finset E) (x y : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) :
    |∏ g ∈ U, x g - ∏ g ∈ U, y g| ≤ ∑ g ∈ U, |x g - y g| := by
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have h1 : x a * ∏ g ∈ s, x g - y a * ∏ g ∈ s, y g =
        x a * (∏ g ∈ s, x g - ∏ g ∈ s, y g) + (x a - y a) * ∏ g ∈ s, y g := by ring
    have hxa : |x a| ≤ 1 := abs_le.2 ⟨by linarith [(hx a).1], (hx a).2⟩
    have hpy : |∏ g ∈ s, y g| ≤ 1 := by
      rw [abs_of_nonneg (prod_nonneg (fun g _ => (hy g).1))]
      exact prod_le_one₀ (fun g _ => (hy g).1) (fun g _ => (hy g).2)
    rw [h1]
    calc |x a * (∏ g ∈ s, x g - ∏ g ∈ s, y g) + (x a - y a) * ∏ g ∈ s, y g|
        ≤ |x a| * |∏ g ∈ s, x g - ∏ g ∈ s, y g| + |x a - y a| * |∏ g ∈ s, y g| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 * ∑ g ∈ s, |x g - y g| + |x a - y a| * 1 := by gcongr
      _ = |x a - y a| + ∑ g ∈ s, |x g - y g| := by ring

theorem abs_partialDeriv_sub_le (f : Finset E → ℝ) (x y : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) (e : E) :
    |partialDeriv e (multilinearExt f) x - partialDeriv e (multilinearExt f) y| ≤
      (∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T|) * ‖x - y‖ := by
  rw [partialDeriv_multilinearExt]
  beta_reduce
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun T hT => ?_))
  have he : e ∈ T := (mem_filter.1 hT).2
  rw [← mul_sub, abs_mul]
  have hc : ((T \ {e}).card : ℝ) = (T.card : ℝ) - 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.2 he), card_singleton,
      Nat.cast_sub (one_le_card.2 ⟨e, he⟩), Nat.cast_one]
  calc |mobius f T| * |∏ g ∈ T \ {e}, x g - ∏ g ∈ T \ {e}, y g|
      ≤ |mobius f T| * ((T \ {e}).card * ‖x - y‖) := by
        gcongr
        refine (abs_prod_sub_prod_le _ x y hx hy).trans ?_
        calc ∑ g ∈ T \ {e}, |x g - y g| ≤ ∑ _g ∈ T \ {e}, ‖x - y‖ :=
              sum_le_sum (fun g _ => by
                have := norm_le_pi_norm (x - y) g
                rwa [Pi.sub_apply, Real.norm_eq_abs] at this)
          _ = (T \ {e}).card * ‖x - y‖ := by rw [sum_const, nsmul_eq_mul]
    _ = ((T.card : ℝ) - 1) * |mobius f T| * ‖x - y‖ := by rw [hc]; ring

theorem meanFieldMap_lipschitz (f : Finset E → ℝ) (K : ℝ)
    (hK : ∀ e, ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| ≤ K)
    (x y : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) :
    ‖meanFieldMap f x - meanFieldMap f y‖ ≤ K / 4 * ‖x - y‖ := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · have h1 : meanFieldMap f x - meanFieldMap f y = 0 := Subsingleton.elim _ _
    have h2 : x - y = 0 := Subsingleton.elim _ _
    rw [h1, h2, norm_zero, mul_zero]
  · have hK0 : 0 ≤ K := (row_nonneg f e₀).trans (hK e₀)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg hK0 (by norm_num)) (norm_nonneg _))]
    intro e
    rw [Pi.sub_apply, Real.norm_eq_abs]
    show |(1 + Real.exp (partialDeriv e (multilinearExt f) x))⁻¹ -
      (1 + Real.exp (partialDeriv e (multilinearExt f) y))⁻¹| ≤ K / 4 * ‖x - y‖
    refine (abs_inv_one_add_exp_sub_le _ _).trans ?_
    have h1 := abs_partialDeriv_sub_le f x y hx hy e
    have h2 := mul_le_mul_of_nonneg_right (hK e) (norm_nonneg (x - y))
    linarith

/-! ### The minimizer of the free energy -/

theorem update_mem_cube (z : E → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (e : E) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ g, 0 ≤ Function.update z e t g ∧ Function.update z e t g ≤ 1 := by
  intro g
  by_cases hg : g = e
  · subst hg
    rw [Function.update_self]
    exact ⟨h0, h1⟩
  · rw [Function.update_of_ne hg]
    exact hz g

theorem exists_minimizer (f : Finset E → ℝ) :
    ∃ x : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → freeEnergy f x ≤ freeEnergy f y := by
  have hcont : Continuous (freeEnergy f) := by
    unfold freeEnergy multilinearExt
    fun_prop
  have hK : IsCompact (Set.univ.pi fun _ : E => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn
    ⟨fun _ => 0, Set.mem_univ_pi.2 (fun _ => Set.mem_Icc.2 ⟨le_refl _, zero_le_one⟩)⟩
    hcont.continuousOn
  refine ⟨x, fun e => Set.mem_Icc.1 (Set.mem_univ_pi.1 hx e), fun y hy => ?_⟩
  exact isMinOn_iff.1 hmin y (Set.mem_univ_pi.2 (fun e => Set.mem_Icc.2 (hy e)))

theorem freeEnergy_update_sub (f : Finset E → ℝ) (z : E → ℝ) (e : E) (s t : ℝ) :
    freeEnergy f (Function.update z e t) - freeEnergy f (Function.update z e s) =
      (t - s) * partialDeriv e (multilinearExt f) z -
        (Real.negMulLog t + Real.negMulLog (1 - t)) +
          (Real.negMulLog s + Real.negMulLog (1 - s)) := by
  unfold freeEnergy
  rw [sum_update_comp (fun s => Real.negMulLog s + Real.negMulLog (1 - s)) z e t,
    sum_update_comp (fun s => Real.negMulLog s + Real.negMulLog (1 - s)) z e s,
    multilinearExt_eq_sum_mobius', multilinearExt_eq_sum_mobius',
    sum_prod_update univ (mobius f) (fun T => T) z e t,
    sum_prod_update univ (mobius f) (fun T => T) z e s, partialDeriv_multilinearExt]
  beta_reduce
  ring

theorem minimizer_interior (f : Finset E → ℝ) (z : E → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1)
    (hmin : ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → freeEnergy f z ≤ freeEnergy f y)
    (e : E) : 0 < z e ∧ z e < 1 := by
  obtain ⟨B, hB⟩ : ∃ B, partialDeriv e (multilinearExt f) z = B := ⟨_, rfl⟩
  have hs0 : 0 < Real.exp (-|B| - 1) := Real.exp_pos _
  have hs1 : Real.exp (-|B| - 1) < 1 := Real.exp_lt_one_iff.2 (by linarith [abs_nonneg B])
  have hneg : Real.negMulLog (Real.exp (-|B| - 1)) = Real.exp (-|B| - 1) * (|B| + 1) := by
    unfold Real.negMulLog
    rw [Real.log_exp]
    ring
  have hB1 := mul_le_mul_of_nonneg_left (le_abs_self B) hs0.le
  have hB2 := mul_le_mul_of_nonneg_left (neg_le_abs B) hs0.le
  constructor
  · by_contra hcon
    have hze : z e = 0 := le_antisymm (not_lt.1 hcon) (hz e).1
    have key := freeEnergy_update_sub f z e (z e) (Real.exp (-|B| - 1))
    rw [Function.update_eq_self, hB, hze] at key
    have hle := hmin _ (update_mem_cube z hz e hs0.le hs1.le)
    have hn1 : 0 ≤ Real.negMulLog (1 - Real.exp (-|B| - 1)) :=
      Real.negMulLog_nonneg (by linarith) (by linarith)
    simp only [sub_zero, Real.negMulLog_zero, Real.negMulLog_one, add_zero] at key
    linarith
  · by_contra hcon
    have hze : z e = 1 := le_antisymm (hz e).2 (not_lt.1 hcon)
    have key := freeEnergy_update_sub f z e (z e) (1 - Real.exp (-|B| - 1))
    rw [Function.update_eq_self, hB, hze] at key
    have ht0 : 0 ≤ 1 - Real.exp (-|B| - 1) := by linarith
    have ht1 : 1 - Real.exp (-|B| - 1) ≤ 1 := by linarith
    have hle := hmin _ (update_mem_cube z hz e ht0 ht1)
    have hn1 : 0 ≤ Real.negMulLog (1 - Real.exp (-|B| - 1)) :=
      Real.negMulLog_nonneg (by linarith) (by linarith)
    simp only [sub_self, sub_sub_cancel, Real.negMulLog_zero, Real.negMulLog_one,
      add_zero] at key
    linarith

theorem minimizer_fixed (f : Finset E → ℝ) (z : E → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1)
    (hmin : ∀ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → freeEnergy f z ≤ freeEnergy f y) :
    meanFieldMap f z = z := by
  funext e
  have hint := minimizer_interior f z hz hmin e
  have hloc : IsLocalMin (fun t => freeEnergy f (Function.update z e t)) (z e) := by
    refine Filter.mem_of_superset (Ioo_mem_nhds hint.1 hint.2) (fun t ht => ?_)
    show freeEnergy f (Function.update z e (z e)) ≤ freeEnergy f (Function.update z e t)
    rw [Function.update_eq_self]
    exact hmin _ (update_mem_cube z hz e ht.1.le ht.2.le)
  have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_freeEnergy_update f z e hint.1 hint.2)
  have hD : partialDeriv e (multilinearExt f) z = Real.log (1 - z e) - Real.log (z e) := by
    linarith
  show (1 + Real.exp (partialDeriv e (multilinearExt f) z))⁻¹ = z e
  rw [hD, Real.exp_sub, Real.exp_log (sub_pos.2 hint.2), Real.exp_log hint.1,
    one_add_div hint.1.ne', inv_div]
  simp

theorem fixed_unique (f : Finset E → ℝ) (K : ℝ)
    (hK : ∀ e, ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| ≤ K)
    (hK4 : K < 4) (x z : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1)
    (hGx : meanFieldMap f x = x) (hGz : meanFieldMap f z = z) : z = x := by
  have h := meanFieldMap_lipschitz f K hK z x hz hx
  rw [hGz, hGx] at h
  have h0 : ‖z - x‖ ≤ 0 := by nlinarith [norm_nonneg (z - x)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ### Proposition 4.3, item 1, and Theorem 4.2 -/

theorem dobrushin_meanField' (f : Finset E → ℝ) (K : ℝ)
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
  have hQ : ∀ x : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) → ∀ v : E → ℝ,
      |∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (multilinearExt f)) x * v e'| ≤
        K * ∑ e, v e ^ 2 := by
    intro x hx v
    refine (abs_quadratic_hessian_le f x hx v).trans ?_
    rw [mul_sum]
    refine sum_le_sum (fun e _ => ?_)
    calc v e ^ 2 * ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T|
        ≤ v e ^ 2 * K := mul_le_mul_of_nonneg_left (hK e) (sq_nonneg _)
      _ = K * v e ^ 2 := mul_comm _ _
  obtain ⟨x, hxc, hmin⟩ := exists_minimizer f
  have hfix := minimizer_fixed f x hxc hmin
  have hfixu : ∀ z : E → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → meanFieldMap f z = z → z = x :=
    fun z hz hGz => fixed_unique f K hK hK4 x z hxc hz hfix hGz
  refine ⟨hQ, ?_, meanFieldMap_lipschitz f K hK, x, fun e => minimizer_interior f x hxc hmin e,
    hmin, ?_, hfix, hfixu⟩
  · intro y hy v
    have hy' : ∀ e, 0 ≤ y e ∧ y e ≤ 1 := fun e => ⟨(hy e).1.le, (hy e).2.le⟩
    rw [quad_freeEnergy f y hy v]
    have h1 := hQ y hy' v
    have h2 : 4 * ∑ e, v e ^ 2 ≤ ∑ e, v e ^ 2 * ((y e)⁻¹ + (1 - y e)⁻¹) := by
      rw [mul_sum]
      refine sum_le_sum (fun e _ => ?_)
      calc 4 * v e ^ 2 = v e ^ 2 * 4 := mul_comm _ _
        _ ≤ v e ^ 2 * ((y e)⁻¹ + (1 - y e)⁻¹) :=
          mul_le_mul_of_nonneg_left (four_le_inv_add_inv (hy e).1 (hy e).2) (sq_nonneg _)
    have h3 := neg_abs_le
      (∑ e, ∑ e', v e * partialDeriv e' (partialDeriv e (multilinearExt f)) y * v e')
    linarith
  · intro z hz hzmin
    exact hfixu z hz (minimizer_fixed f z hz hzmin)

theorem meanField_convexity' (f : Finset E → ℝ) (n : ℕ) (hn : 2 * Fintype.card E ≤ n ^ 2)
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
  have hK : ∀ e, ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| ≤
      Real.sqrt (Real.exp 1) / 2 * C := fun e => interaction_le' f n hn C hC hμ e
  have hs : Real.sqrt (Real.exp 1) / 2 ≤ 1 := by
    have h4 : Real.exp 1 ≤ 2 ^ 2 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have : Real.sqrt (Real.exp 1) ≤ 2 :=
      calc Real.sqrt (Real.exp 1) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt h4
        _ = 2 := Real.sqrt_sq (by norm_num)
    linarith
  refine ⟨fun x hx v => ?_, fun hC4 => ?_⟩
  · refine (abs_quadratic_hessian_le f x hx v).trans ?_
    rw [mul_sum]
    refine sum_le_sum (fun e _ => ?_)
    calc v e ^ 2 * ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T|
        ≤ v e ^ 2 * (Real.sqrt (Real.exp 1) / 2 * C) :=
          mul_le_mul_of_nonneg_left (hK e) (sq_nonneg _)
      _ = Real.sqrt (Real.exp 1) / 2 * C * v e ^ 2 := mul_comm _ _
  · have hK4 : Real.sqrt (Real.exp 1) / 2 * C < 4 :=
      calc Real.sqrt (Real.exp 1) / 2 * C ≤ 1 * C := mul_le_mul_of_nonneg_right hs hC
        _ < 4 := by linarith
    obtain ⟨_, h2, _, x, hx1, hx2, hx3, _, _⟩ := dobrushin_meanField' f _ hK hK4
    exact ⟨h2, x, hx1, hx2, hx3⟩

end KOrderRandomGraphs
