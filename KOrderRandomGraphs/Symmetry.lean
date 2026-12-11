module

public import KOrderRandomGraphs.Mobius

public section

/-!
# Invariance under permutations of the ground set
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem card_permSet (σ : Equiv.Perm E) (S : Finset E) : (permSet σ S).card = S.card := by
  simp [permSet]

theorem sum_powerset_permSet (σ : Equiv.Perm E) (S : Finset E) (g : Finset E → ℝ) :
    ∑ R ∈ (permSet σ S).powerset, g R = ∑ R ∈ S.powerset, g (permSet σ R) := by
  unfold permSet
  simp only [map_eq_image, Equiv.coe_toEmbedding]
  rw [powerset_image, sum_image (fun A _ B _ h => Finset.image_injective σ.injective h)]

theorem mobius_permSet (f : Finset E → ℝ) (σ : Equiv.Perm E) (T : Finset E) :
    mobius f (permSet σ T) = mobius (fun R => f (permSet σ R)) T := by
  unfold mobius
  rw [sum_powerset_permSet]
  simp only [card_permSet]

theorem isInvariant_iff_mobius' (G : Subgroup (Equiv.Perm E)) (f : Finset E → ℝ) :
    IsInvariant G f ↔ IsInvariant G (mobius f) := by
  constructor
  · intro hf σ hσ T
    have : (fun R => f (permSet σ R)) = f := funext (hf σ hσ)
    rw [mobius_permSet, this]
  · intro hμ σ hσ S
    rw [mobius_inversion' f (permSet σ S), mobius_inversion' f S, sum_powerset_permSet]
    exact sum_congr rfl (fun R _ => hμ σ hσ R)

theorem exists_perm_permSet_eq {S T : Finset E} (h : S.card = T.card) :
    ∃ σ : Equiv.Perm E, permSet σ S = T := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, h])
  refine ⟨e.extendSubtype, ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [permSet, mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  · rw [card_permSet, h]

theorem isInvariant_top_iff' (f : Finset E → ℝ) :
    IsInvariant ⊤ f ↔ ∃ φ : ℕ → ℝ, ∀ S, f S = φ S.card := by
  constructor
  · intro hf
    classical
    refine ⟨fun s => if h : ∃ T : Finset E, T.card = s then f h.choose else 0, fun S => ?_⟩
    have h : ∃ T : Finset E, T.card = S.card := ⟨S, rfl⟩
    beta_reduce
    rw [dif_pos h]
    obtain ⟨σ, hσ⟩ := exists_perm_permSet_eq h.choose_spec
    rw [show f S = f (permSet σ h.choose) from by rw [hσ]]
    exact hf σ (Subgroup.mem_top σ) _
  · rintro ⟨φ, hφ⟩ σ _ S
    rw [hφ, hφ, card_permSet]

theorem edgeExchangeable_collapse' (f : Finset E → ℝ) (hf : IsInvariant ⊤ f) (k : ℕ)
    (hk : HasOrderAtMost f k) :
    ∃ μ : ℕ → ℝ, (∀ T, mobius f T = μ T.card) ∧
      ∀ S, f S = ∑ j ∈ range (k + 1), μ j * (S.card.choose j : ℝ) := by
  have hμ : IsInvariant ⊤ (mobius f) := (isInvariant_iff_mobius' ⊤ f).1 hf
  obtain ⟨ψ, hψ⟩ := (isInvariant_top_iff' _).1 hμ
  refine ⟨ψ, hψ, fun S => ?_⟩
  rw [mobius_inversion' f S]
  simp_rw [hψ]
  rw [sum_powerset_apply_card]
  simp_rw [nsmul_eq_mul]
  have ht : ∀ j, k < j → (S.card.choose j : ℝ) * ψ j = 0 := by
    intro j hj
    by_cases hjS : j ≤ S.card
    · obtain ⟨T, hT⟩ := (powersetCard_nonempty (s := S)).2 hjS
      have hTc := (mem_powersetCard.1 hT).2
      rw [← hTc, ← hψ T, hk T (by omega), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hN1 : ∑ j ∈ range (S.card + 1), (S.card.choose j : ℝ) * ψ j =
      ∑ j ∈ range (S.card + k + 1), (S.card.choose j : ℝ) * ψ j := by
    apply sum_subset
    · intro j hj
      simp only [mem_range] at hj ⊢
      omega
    · intro j _ hj
      simp only [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hN2 : ∑ j ∈ range (k + 1), ψ j * (S.card.choose j : ℝ) =
      ∑ j ∈ range (S.card + k + 1), (S.card.choose j : ℝ) * ψ j := by
    simp_rw [mul_comm (ψ _)]
    apply sum_subset
    · intro j hj
      simp only [mem_range] at hj ⊢
      omega
    · intro j _ hj
      simp only [mem_range] at hj
      exact ht j (by omega)
  rw [hN1, hN2]

end KOrderRandomGraphs
