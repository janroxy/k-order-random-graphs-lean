module

public import KOrderRandomGraphs.Defs

public section

/-!
# Möbius inversion on the Boolean lattice of subsets
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Alternating sum over the interval `[R, S]`, weighted from the bottom. -/
theorem sum_interval_neg_one_pow_bot {R S : Finset E} (h : R ⊆ S) :
    ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), (-1 : ℝ) ^ (T.card - R.card) =
      if R = S then 1 else 0 := by
  have hb : ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), (-1 : ℝ) ^ (T.card - R.card) =
      ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card := by
    refine Finset.sum_nbij' (fun T => T \ R) (fun U => U ∪ R) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      simp only [mem_powerset]
      exact sdiff_subset_sdiff hT.1 le_rfl
    · intro U hU
      simp only [mem_powerset] at hU
      simp only [mem_filter, mem_powerset]
      refine ⟨union_subset (hU.trans sdiff_subset) h, subset_union_right⟩
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact sdiff_union_of_subset hT.2
    · intro U hU
      simp only [mem_powerset] at hU
      have hd : Disjoint U R := disjoint_of_subset_left hU disjoint_sdiff_self_left
      exact union_sdiff_cancel_right hd
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      rw [card_sdiff_of_subset hT.2]
  rw [hb]
  have hz : ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card = if S \ R = ∅ then 1 else 0 := by
    have := (sum_powerset_neg_one_pow_card (x := S \ R))
    have h2 : ((∑ m ∈ (S \ R).powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
        ((if S \ R = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [this]
    push_cast at h2
    exact h2
  rw [hz]
  have : S \ R = ∅ ↔ R = S := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h' => Subset.antisymm h h', fun h' => h' ▸ Subset.refl _⟩
  simp only [this]

/-- Alternating sum over the interval `[R, S]`, weighted from the top. -/
theorem sum_interval_neg_one_pow_top {R S : Finset E} (h : R ⊆ S) :
    ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), (-1 : ℝ) ^ (S.card - T.card) =
      if R = S then 1 else 0 := by
  have hb : ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), (-1 : ℝ) ^ (S.card - T.card) =
      ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card := by
    refine Finset.sum_nbij' (fun T => S \ T) (fun U => S \ U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      simp only [mem_powerset]
      exact sdiff_subset_sdiff le_rfl hT.2
    · intro U hU
      simp only [mem_powerset] at hU
      simp only [mem_filter, mem_powerset]
      refine ⟨sdiff_subset, ?_⟩
      intro x hx
      rw [mem_sdiff]
      refine ⟨h hx, fun hxU => ?_⟩
      have := hU hxU
      rw [mem_sdiff] at this
      exact this.2 hx
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact Finset.sdiff_sdiff_eq_self hT.1
    · intro U hU
      simp only [mem_powerset] at hU
      exact Finset.sdiff_sdiff_eq_self (hU.trans sdiff_subset)
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      rw [card_sdiff_of_subset hT.1]
  rw [hb]
  have hz : ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card = if S \ R = ∅ then 1 else 0 := by
    have := (sum_powerset_neg_one_pow_card (x := S \ R))
    have h2 : ((∑ m ∈ (S \ R).powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
        ((if S \ R = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [this]
    push_cast at h2
    exact h2
  rw [hz]
  have : S \ R = ∅ ↔ R = S := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h' => Subset.antisymm h h', fun h' => h' ▸ Subset.refl _⟩
  simp only [this]

/-- Exchange of the two sums over `R ⊆ T ⊆ S`. -/
theorem sum_powerset_powerset_comm (S : Finset E) (g : Finset E → Finset E → ℝ) :
    ∑ T ∈ S.powerset, ∑ R ∈ T.powerset, g T R =
      ∑ R ∈ S.powerset, ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), g T R := by
  apply Finset.sum_comm'
  intro T R
  simp only [mem_powerset, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩, h2.trans h1⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨h1, h2⟩

theorem mobius_inversion' (f : Finset E → ℝ) (S : Finset E) :
    f S = ∑ T ∈ S.powerset, mobius f T := by
  unfold mobius
  rw [sum_powerset_powerset_comm S (fun T R => (-1 : ℝ) ^ (T.card - R.card) * f R)]
  have : ∀ R ∈ S.powerset,
      ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), (-1 : ℝ) ^ (T.card - R.card) * f R =
        if R = S then f S else 0 := by
    intro R hR
    rw [← sum_mul, sum_interval_neg_one_pow_bot (mem_powerset.1 hR)]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl this, sum_ite_eq' S.powerset S (fun _ => f S)]
  simp

theorem mobius_unique' (f μ : Finset E → ℝ) (h : ∀ S, f S = ∑ T ∈ S.powerset, μ T) :
    μ = mobius f := by
  funext T
  unfold mobius
  simp_rw [h]
  simp_rw [mul_sum]
  rw [sum_powerset_powerset_comm T (fun R Q => (-1 : ℝ) ^ (T.card - R.card) * μ Q)]
  have : ∀ Q ∈ T.powerset,
      ∑ R ∈ T.powerset.filter (fun R => Q ⊆ R), (-1 : ℝ) ^ (T.card - R.card) * μ Q =
        if Q = T then μ T else 0 := by
    intro Q hQ
    rw [← sum_mul, sum_interval_neg_one_pow_top (mem_powerset.1 hQ)]
    split_ifs with h'
    · rw [h', one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl this, sum_ite_eq' T.powerset T (fun _ => μ T)]
  simp

theorem mobius_empty (f : Finset E → ℝ) : mobius f ∅ = f ∅ := by
  simp [mobius]

end KOrderRandomGraphs
