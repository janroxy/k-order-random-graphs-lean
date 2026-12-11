module

public import KOrderRandomGraphs.Gibbs
public import Mathlib.Combinatorics.SetFamily.FourFunctions

public section

/-!
# Submodularity, the FKG lattice condition and the symmetric criterion
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem isSubmodular_iff_fkgLattice' (f : Finset E → ℝ) :
    IsSubmodular f ↔
      ∀ A B : Finset E, gibbs f A * gibbs f B ≤ gibbs f (A ∪ B) * gibbs f (A ∩ B) := by
  have hZ := partitionFunction_pos f
  have key : ∀ A B : Finset E,
      (gibbs f A * gibbs f B ≤ gibbs f (A ∪ B) * gibbs f (A ∩ B)) ↔
        f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
    intro A B
    unfold gibbs
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right (mul_pos hZ hZ),
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    constructor <;> intro h <;> linarith
  exact forall₂_congr fun A B => (key A B).symm

theorem fkg_positive_association' (f : Finset E → ℝ) (hf : IsSubmodular f)
    (𝒜 ℬ : Finset (Finset E)) (h𝒜 : IsUpperSet (𝒜 : Set (Finset E)))
    (hℬ : IsUpperSet (ℬ : Set (Finset E))) :
    (∑ S ∈ 𝒜, gibbs f S) * (∑ S ∈ ℬ, gibbs f S) ≤ ∑ S ∈ 𝒜 ∩ ℬ, gibbs f S := by
  have hlat := (isSubmodular_iff_fkgLattice' f).1 hf
  let i𝒜 : Finset E → ℝ := fun S => if S ∈ 𝒜 then 1 else 0
  let iℬ : Finset E → ℝ := fun S => if S ∈ ℬ then 1 else 0
  have hmono : ∀ 𝒞 : Finset (Finset E), IsUpperSet (𝒞 : Set (Finset E)) →
      Monotone (fun S : Finset E => if S ∈ 𝒞 then (1 : ℝ) else 0) := by
    intro 𝒞 h𝒞 S T hST
    dsimp only
    by_cases hS : S ∈ 𝒞
    · have hT : T ∈ 𝒞 := by
        have := h𝒞 hST (by simpa using hS)
        simpa using this
      simp [hS, hT]
    · split_ifs <;> norm_num
  have key := fkg (μ := gibbs f) (f := i𝒜) (g := iℬ)
    (fun S => (gibbs_pos f S).le)
    (fun S => by dsimp [i𝒜]; split_ifs <;> norm_num)
    (fun S => by dsimp [iℬ]; split_ifs <;> norm_num)
    (hmono 𝒜 h𝒜) (hmono ℬ hℬ)
    (fun a b => by rw [inf_eq_inter, sup_eq_union, mul_comm (gibbs f (a ∩ b))]; exact hlat a b)
  rw [sum_gibbs, one_mul] at key
  have h1 : ∀ 𝒞 : Finset (Finset E),
      ∑ S, gibbs f S * (if S ∈ 𝒞 then (1 : ℝ) else 0) = ∑ S ∈ 𝒞, gibbs f S := by
    intro 𝒞
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter]
  have h2 : ∑ S, gibbs f S * (i𝒜 S * iℬ S) = ∑ S ∈ 𝒜 ∩ ℬ, gibbs f S := by
    rw [← h1 (𝒜 ∩ ℬ)]
    refine sum_congr rfl (fun S _ => ?_)
    dsimp only [i𝒜, iℬ]
    by_cases ha : S ∈ 𝒜 <;> by_cases hb : S ∈ ℬ <;> simp [ha, hb]
  rw [h2, h1 𝒜, h1 ℬ] at key
  exact key

/-! ### Functions of the cardinality -/

/-- Second difference of `s ↦ ∑_{j ≤ k} μ_j C(s, j)`. -/
theorem second_difference_choose (μ : ℕ → ℝ) (k s : ℕ) :
    (∑ j ∈ range (k + 1), μ j * ((s + 2).choose j : ℝ)) -
        2 * (∑ j ∈ range (k + 1), μ j * ((s + 1).choose j : ℝ)) +
        ∑ j ∈ range (k + 1), μ j * (s.choose j : ℝ) =
      ∑ j ∈ Icc 2 k, μ j * (s.choose (j - 2) : ℝ) := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  have hterm : ∀ j ∈ range (k + 1),
      μ j * ((s + 2).choose j : ℝ) - 2 * (μ j * ((s + 1).choose j : ℝ)) +
          μ j * (s.choose j : ℝ) =
        if 2 ≤ j then μ j * (s.choose (j - 2) : ℝ) else 0 := by
    intro j _
    rcases j with _ | _ | i
    · simp only [Nat.choose_zero_right, Nat.cast_one]
      simp
      ring
    · simp only [zero_add, Nat.choose_one_right]
      push_cast
      try simp
      ring
    · have e1 : (s + 2).choose (i + 2) = s.choose i + 2 * s.choose (i + 1) + s.choose (i + 2) := by
        rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ']
        ring
      have e2 : (s + 1).choose (i + 2) = s.choose (i + 1) + s.choose (i + 2) := by
        rw [Nat.choose_succ_succ']
      rw [if_pos (by omega), show i + 1 + 1 - 2 = i by omega, e1, e2]
      push_cast
      ring
  rw [sum_congr rfl hterm, ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_Icc]
  omega

/-- Concave sequences have the exchange property used for submodularity. -/
theorem concave_exchange (ψ : ℕ → ℝ) (m : ℕ)
    (hψ : ∀ s, s + 2 ≤ m → ψ (s + 2) - ψ (s + 1) ≤ ψ (s + 1) - ψ s) :
    ∀ i c b, c ≤ b → b + i ≤ m → ψ (b + i) - ψ b ≤ ψ (c + i) - ψ c := by
  -- increments are non-increasing
  have hd : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ + 1 ≤ m →
      ψ (t₂ + 1) - ψ t₂ ≤ ψ (t₁ + 1) - ψ t₁ := by
    intro t₁ t₂ h12 h2m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => simp
    | succ d ih =>
      have := hψ (t₁ + d) (by omega)
      have ih' := ih (by omega) (by omega)
      rw [show t₁ + (d + 1) = t₁ + d + 1 by ring, show t₁ + d + 1 + 1 = t₁ + d + 2 by ring]
      linarith
  intro i
  induction i with
  | zero => intro c b _ _; simp
  | succ i ih =>
    intro c b hcb hbm
    have h1 := ih c b hcb (by omega)
    have h2 := hd (c + i) (b + i) (by omega) (by omega)
    rw [show b + (i + 1) = b + i + 1 by ring, show c + (i + 1) = c + i + 1 by ring]
    linarith

theorem isSubmodular_ofCard_iff (ψ : ℕ → ℝ) :
    IsSubmodular (ofCard (E := E) ψ) ↔
      ∀ s : ℕ, s + 2 ≤ Fintype.card E → ψ (s + 2) - 2 * ψ (s + 1) + ψ s ≤ 0 := by
  constructor
  · intro h s hs
    obtain ⟨T, hT⟩ := (powersetCard_nonempty (n := s + 2) (s := (univ : Finset E))).2
      (by rw [card_univ]; exact hs)
    have hTc := (mem_powersetCard.1 hT).2
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < T.card)
    have hu : T.erase a ∪ T.erase b = T := by
      ext x
      simp only [mem_union, mem_erase]
      constructor
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
      · intro hx
        by_cases hxa : x = a
        · right; exact ⟨by rw [hxa]; exact hab, hx⟩
        · left; exact ⟨hxa, hx⟩
    have hi : T.erase a ∩ T.erase b = (T.erase a).erase b := by
      ext x
      simp only [mem_inter, mem_erase]
      tauto
    have hca : (T.erase a).card = s + 1 := by rw [card_erase_of_mem ha]; omega
    have hcb : (T.erase b).card = s + 1 := by rw [card_erase_of_mem hb]; omega
    have hcab : ((T.erase a).erase b).card = s := by
      rw [card_erase_of_mem (mem_erase.2 ⟨fun h => hab h.symm, hb⟩), hca]; rfl
    have := h (T.erase a) (T.erase b)
    simp only [ofCard, hu, hi, hTc, hca, hcb, hcab] at this
    linarith
  · intro h A B
    simp only [ofCard]
    have hψ : ∀ s, s + 2 ≤ Fintype.card E → ψ (s + 2) - ψ (s + 1) ≤ ψ (s + 1) - ψ s := by
      intro s hs
      have := h s hs
      linarith
    have hcu := card_union_add_card_inter A B
    have hia : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
    have hib : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
    have hum : (A ∪ B).card ≤ Fintype.card E := card_le_univ _
    have := concave_exchange ψ (Fintype.card E) hψ (A.card - (A ∩ B).card) (A ∩ B).card B.card
      hib (by omega)
    rw [show B.card + (A.card - (A ∩ B).card) = (A ∪ B).card by omega,
      show (A ∩ B).card + (A.card - (A ∩ B).card) = A.card by omega] at this
    linarith

theorem isSubmodular_symmetric_iff' (μ : ℕ → ℝ) (k : ℕ) :
    IsSubmodular (ofCard (E := E) fun s => ∑ j ∈ range (k + 1), μ j * (s.choose j : ℝ)) ↔
      ∀ s : ℕ, s + 2 ≤ Fintype.card E →
        ∑ j ∈ Icc 2 k, μ j * (s.choose (j - 2) : ℝ) ≤ 0 := by
  rw [isSubmodular_ofCard_iff]
  simp only [second_difference_choose]

end KOrderRandomGraphs
