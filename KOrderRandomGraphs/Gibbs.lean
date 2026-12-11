module

public import KOrderRandomGraphs.Mobius

public section

/-!
# Gibbs measures of set functions
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem partitionFunction_pos (f : Finset E → ℝ) : 0 < partitionFunction f :=
  Finset.sum_pos (fun S _ => Real.exp_pos _) univ_nonempty

theorem gibbs_pos (f : Finset E → ℝ) (S : Finset E) : 0 < gibbs f S :=
  div_pos (Real.exp_pos _) (partitionFunction_pos f)

theorem sum_gibbs (f : Finset E → ℝ) : ∑ S : Finset E, gibbs f S = 1 := by
  unfold gibbs
  rw [← sum_div]
  exact div_self (ne_of_gt (partitionFunction_pos f))

theorem gibbs_div (f : Finset E → ℝ) (A B : Finset E) :
    gibbs f A / gibbs f B = Real.exp (f B - f A) := by
  have hZ := ne_of_gt (partitionFunction_pos f)
  unfold gibbs
  rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  ring_nf

theorem eq_of_gibbs_eq {f g : Finset E → ℝ} (h : ∀ S, gibbs f S = gibbs g S)
    (h0 : f ∅ = g ∅) : f = g := by
  funext S
  have h1 := gibbs_div f ∅ S
  have h2 := gibbs_div g ∅ S
  rw [h ∅, h S, h2] at h1
  have := Real.exp_injective h1
  linarith

theorem gibbs_representation' (P : Finset E → ℝ) (hpos : ∀ S, 0 < P S)
    (hsum : ∑ S : Finset E, P S = 1) :
    ∃! f : Finset E → ℝ, f ∅ = 0 ∧ ∀ S, gibbs f S = P S := by
  set f : Finset E → ℝ := fun S => Real.log (P ∅) - Real.log (P S) with hf
  have hexp : ∀ S, Real.exp (-f S) = P S / P ∅ := by
    intro S
    simp only [hf, neg_sub]
    rw [Real.exp_sub, Real.exp_log (hpos S), Real.exp_log (hpos ∅)]
  have hZ : partitionFunction f = 1 / P ∅ := by
    unfold partitionFunction
    simp_rw [hexp]
    rw [← sum_div, hsum]
  have hg : ∀ S, gibbs f S = P S := by
    intro S
    unfold gibbs
    rw [hexp, hZ]
    have := ne_of_gt (hpos ∅)
    field_simp
  refine ⟨f, ⟨by simp [hf], hg⟩, ?_⟩
  rintro g ⟨hg0, hgP⟩
  exact eq_of_gibbs_eq (fun S => by rw [hgP, hg]) (by rw [hg0]; simp [hf])

/-- The factor of an independent-edge model, written over the common denominator. -/
theorem indep_factor (a : ℝ) (b : Prop) [Decidable b] :
    (if b then (1 + Real.exp a)⁻¹ else 1 - (1 + Real.exp a)⁻¹) =
      (if b then Real.exp (-a) else 1) / (1 + Real.exp (-a)) := by
  have hx := Real.exp_pos a
  rw [Real.exp_neg]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

theorem gibbs_modular (a : E → ℝ) (S : Finset E) :
    gibbs (fun S => ∑ e ∈ S, a e) S =
      ∏ e : E, if e ∈ S then (1 + Real.exp (a e))⁻¹ else 1 - (1 + Real.exp (a e))⁻¹ := by
  have hprod : ∀ T : Finset E, Real.exp (-∑ e ∈ T, a e) = ∏ e ∈ T, Real.exp (-a e) := by
    intro T
    rw [← sum_neg_distrib, Real.exp_sum]
  have hZ : partitionFunction (fun S => ∑ e ∈ S, a e) = ∏ e : E, (1 + Real.exp (-a e)) := by
    unfold partitionFunction
    rw [prod_one_add, powerset_univ]
    simp_rw [hprod]
  unfold gibbs
  rw [hZ, hprod]
  simp_rw [indep_factor]
  rw [prod_div_distrib, prod_ite_mem, univ_inter]

/-- An order-one function vanishing at `∅` is modular. -/
theorem eq_sum_of_hasOrderAtMost_one (f : Finset E → ℝ) (hf : f ∅ = 0)
    (h : HasOrderAtMost f 1) (S : Finset E) :
    f S = ∑ e ∈ S, mobius f {e} := by
  rw [mobius_inversion' f S]
  have hsub : powersetCard 1 S ⊆ S.powerset :=
    fun T hT => mem_powerset.2 (mem_powersetCard.1 hT).1
  rw [← sum_subset hsub]
  · rw [powersetCard_one, sum_map]
    rfl
  · intro T hT hT1
    rw [mem_powerset] at hT
    rw [mem_powersetCard] at hT1
    have hc : T.card ≠ 1 := fun hc => hT1 ⟨hT, hc⟩
    rcases Nat.lt_or_gt_of_ne hc with hlt | hgt
    · have : T = ∅ := card_eq_zero.mp (by omega)
      rw [this, mobius_empty, hf]
    · exact h T hgt

theorem mobius_modular (a : E → ℝ) (T : Finset E) :
    mobius (fun S => ∑ e ∈ S, a e) T = ∑ e : E, if T = {e} then a e else 0 := by
  have := mobius_unique' (fun S => ∑ e ∈ S, a e)
    (fun T => ∑ e : E, if T = {e} then a e else 0) ?_
  · exact (congrFun this T).symm
  · intro S
    rw [sum_comm]
    simp_rw [sum_ite_eq' S.powerset]
    simp only [mem_powerset, singleton_subset_iff]
    rw [sum_ite_mem, univ_inter]

theorem hasOrderAtMost_one_iff_independent' (f : Finset E → ℝ) (hf : f ∅ = 0) :
    HasOrderAtMost f 1 ↔
      ∀ S : Finset E, gibbs f S =
        ∏ e : E, if e ∈ S then (1 + Real.exp (mobius f {e}))⁻¹
                 else 1 - (1 + Real.exp (mobius f {e}))⁻¹ := by
  constructor
  · intro h S
    have hfe : f = fun S => ∑ e ∈ S, mobius f {e} :=
      funext (eq_sum_of_hasOrderAtMost_one f hf h)
    conv_lhs => rw [hfe]
    exact gibbs_modular _ S
  · intro h
    set g : Finset E → ℝ := fun S => ∑ e ∈ S, mobius f {e} with hg
    have hfg : f = g := by
      refine eq_of_gibbs_eq (fun S => ?_) (by simp [hg, hf])
      rw [h S, hg, gibbs_modular]
    intro T hT
    rw [hfg, hg, mobius_modular]
    refine sum_eq_zero (fun e _ => ?_)
    rw [if_neg]
    rintro rfl
    simp at hT

end KOrderRandomGraphs
