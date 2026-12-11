module

public import KOrderRandomGraphs.Gibbs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

public section

/-!
# Shapley values and conditional odds
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Adding `e ∉ S` changes `f` by the sum of the Möbius coefficients of the sets
`insert e R`, `R ⊆ S`. -/
theorem marginal_eq_sum_mobius (f : Finset E → ℝ) (e : E) (S : Finset E) (he : e ∉ S) :
    f (insert e S) - f S = ∑ R ∈ S.powerset, mobius f (insert e R) := by
  rw [mobius_inversion' f (insert e S), sum_powerset_insert he]
  conv_lhs => rw [mobius_inversion' f S]
  ring

theorem conditional_odds' (f : Finset E → ℝ) (e : E) (S : Finset E) (he : e ∉ S) :
    gibbs f (insert e S) / gibbs f S =
      Real.exp (-∑ R ∈ S.powerset, mobius f (insert e R)) := by
  rw [gibbs_div, ← marginal_eq_sum_mobius f e S he]
  ring_nf

/-- The orderings in which `e` comes after every other element of `T`. -/
def lastIn (T : Finset E) (e : E) : Finset (E ≃ Fin (Fintype.card E)) :=
  univ.filter fun σ => ∀ x ∈ T, x ≠ e → σ x < σ e

theorem card_lastIn_eq {T : Finset E} {e t : E} (he : e ∈ T) (ht : t ∈ T) :
    (lastIn T t).card = (lastIn T e).card := by
  refine card_nbij' (fun σ => (Equiv.swap t e).trans σ) (fun σ => (Equiv.swap t e).trans σ)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [lastIn, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    intro x hx hxe
    simp only [Equiv.trans_apply, Equiv.swap_apply_right]
    by_cases hxt : x = t
    · rw [hxt, Equiv.swap_apply_left]
      exact hσ e he (fun h => hxe (hxt.trans h.symm))
    · rw [Equiv.swap_apply_of_ne_of_ne hxt hxe]
      exact hσ x hx hxt
  · intro σ hσ
    simp only [lastIn, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    intro x hx hxt
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    by_cases hxe : x = e
    · rw [hxe, Equiv.swap_apply_right]
      exact hσ t ht (fun h => hxt (hxe.trans h.symm))
    · rw [Equiv.swap_apply_of_ne_of_ne hxt hxe]
      exact hσ x hx hxe
  · intro σ _
    ext x
    simp [Equiv.swap_apply_self]
  · intro σ _
    ext x
    simp [Equiv.swap_apply_self]

theorem card_lastIn_mul (T : Finset E) {e : E} (he : e ∈ T) :
    (lastIn T e).card * T.card = (Fintype.card E).factorial := by
  have hsum : ∑ t ∈ T, (lastIn T t).card = (Fintype.card E).factorial := by
    have h1 : ∑ t ∈ T, (lastIn T t).card =
        ∑ σ : E ≃ Fin (Fintype.card E), (T.filter fun t => ∀ x ∈ T, x ≠ t → σ x < σ t).card := by
      simp only [lastIn, card_filter]
      exact sum_comm
    have h2 : ∀ σ : E ≃ Fin (Fintype.card E),
        (T.filter fun t => ∀ x ∈ T, x ≠ t → σ x < σ t).card = 1 := by
      intro σ
      rw [card_eq_one]
      obtain ⟨t, htT, htmax⟩ := exists_max_image T σ ⟨e, he⟩
      refine ⟨t, ?_⟩
      ext u
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨huT, hu⟩
        by_contra hne
        have h1 := hu t htT (fun h => hne h.symm)
        have h2 := htmax u huT
        exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
      · rintro rfl
        refine ⟨htT, fun x hx hxu => lt_of_le_of_ne (htmax x hx) ?_⟩
        intro h
        exact hxu (σ.injective h)
    rw [h1, sum_congr rfl (fun σ _ => h2 σ), sum_const, card_univ, smul_eq_mul, mul_one,
      Fintype.card_equiv (Fintype.equivFin E)]
  rw [← hsum, sum_congr rfl (fun t ht => card_lastIn_eq he ht), sum_const, smul_eq_mul,
    mul_comm]

theorem shapley_eq_sum_mobius' (f : Finset E → ℝ) (e : E) :
    shapley f e = ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T), mobius f T / (T.card : ℝ) := by
  have hpred : ∀ σ : E ≃ Fin (Fintype.card E), e ∉ predecessors σ e := by
    intro σ h
    simp [predecessors] at h
  unfold shapley
  simp_rw [fun σ => marginal_eq_sum_mobius f e (predecessors σ e) (hpred σ)]
  -- sum over all `R` not containing `e`, with the indicator `R ⊆ predecessors σ e`
  have hR : ∀ σ : E ≃ Fin (Fintype.card E),
      ∑ R ∈ (predecessors σ e).powerset, mobius f (insert e R) =
        ∑ R ∈ univ.filter (fun R : Finset E => e ∉ R),
          if R ⊆ predecessors σ e then mobius f (insert e R) else 0 := by
    intro σ
    rw [← sum_filter]
    apply sum_congr
    · ext R
      simp only [mem_powerset, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        exact ⟨fun heR => hpred σ (h heR), h⟩
      · exact fun h => h.2
    · intro _ _
      rfl
  simp_rw [hR]
  rw [sum_comm, mul_sum]
  -- each `R` is counted `|E|! / (|R| + 1)` times
  have hcount : ∀ R ∈ univ.filter (fun R : Finset E => e ∉ R),
      ((Fintype.card E).factorial : ℝ)⁻¹ *
          ∑ σ : E ≃ Fin (Fintype.card E),
            (if R ⊆ predecessors σ e then mobius f (insert e R) else 0) =
        mobius f (insert e R) / ((insert e R).card : ℝ) := by
    intro R hR
    simp only [mem_filter, mem_univ, true_and] at hR
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hset : (univ.filter fun σ : E ≃ Fin (Fintype.card E) => R ⊆ predecessors σ e) =
        lastIn (insert e R) e := by
      ext σ
      simp only [lastIn, mem_filter, mem_univ, true_and]
      constructor
      · intro h x hx hxe
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact absurd rfl hxe
        · have := h hx
          simpa [predecessors] using this
      · intro h x hx
        simp only [predecessors, mem_filter, mem_univ, true_and]
        exact h x (mem_insert_of_mem hx) (fun hxe => hR (hxe ▸ hx))
    rw [hset]
    have hm := card_lastIn_mul (insert e R) (mem_insert_self e R)
    have hpos : (0 : ℝ) < ((insert e R).card : ℝ) := by
      exact_mod_cast card_pos.2 ⟨e, mem_insert_self e R⟩
    have hfac : (0 : ℝ) < ((Fintype.card E).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hm' : ((lastIn (insert e R) e).card : ℝ) * ((insert e R).card : ℝ) =
        ((Fintype.card E).factorial : ℝ) := by exact_mod_cast hm
    field_simp
    rw [← hm']
    ring
  rw [sum_congr rfl hcount]
  -- reindex `R ↦ insert e R`
  refine sum_nbij' (fun R => insert e R) (fun T => T.erase e) ?_ ?_ ?_ ?_ ?_
  · intro R _
    simp
  · intro T hT
    simp
  · intro R hR
    simp only [mem_filter, mem_univ, true_and] at hR
    exact erase_insert hR
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    exact insert_erase hT
  · intro R _
    rfl

end KOrderRandomGraphs
