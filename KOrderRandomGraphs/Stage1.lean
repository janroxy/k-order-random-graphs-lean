module

public import KOrderRandomGraphs.V2
public import Mathlib

public section

/-!
# Stage 1: combinatorial results of Paper 1 v2

Proofs of the finite statements of Sections 3 to 6 that need no analysis: the dimension of an
invariant model class and its nesting (Proposition 3.3), the row-sum form of the interaction
constant and its explicit bound (Section 4.2, Corollary 4.4), the Shapley values under symmetry
(Corollary 5.4), the Möbius form of the multilinear extension (Section 5.1), and the exact
partition function of a fully edge-symmetric model (Proposition 6.3).
-/

namespace KOrderRandomGraphs

open Finset
open scoped Nat

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### Sums over the supersets of a fixed set -/

theorem sum_superset_eq (A : Finset E) (h : Finset E → ℝ) :
    ∑ T ∈ univ.filter (fun T => A ⊆ T), h T = ∑ R ∈ (univ \ A).powerset, h (A ∪ R) := by
  refine sum_nbij' (fun T => T \ A) (fun R => A ∪ R) ?_ ?_ ?_ ?_ ?_
  · intro T _
    rw [mem_powerset]
    exact sdiff_subset_sdiff (subset_univ T) (subset_refl A)
  · intro R _
    rw [mem_filter]
    exact ⟨mem_univ _, subset_union_left⟩
  · intro T hT
    exact union_sdiff_of_subset (mem_filter.1 hT).2
  · intro R hR
    exact union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.1 hR))
  · intro T hT
    rw [union_sdiff_of_subset (mem_filter.1 hT).2]

theorem sum_superset_card (A : Finset E) (g : ℕ → ℝ) :
    ∑ T ∈ univ.filter (fun T => A ⊆ T), g T.card =
      ∑ i ∈ range (Fintype.card E - A.card + 1),
        ((Fintype.card E - A.card).choose i : ℝ) * g (A.card + i) := by
  rw [sum_superset_eq A (fun T => g T.card)]
  have h1 : ∀ R ∈ (univ \ A).powerset, g (A ∪ R).card = g (A.card + R.card) := by
    intro R hR
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right (mem_powerset.1 hR))]
  rw [sum_congr rfl h1]
  have h2 := sum_powerset_apply_card (fun n => g (A.card + n)) (x := univ \ A)
  rw [h2, card_sdiff_of_subset (subset_univ A), card_univ]
  simp only [nsmul_eq_mul]

theorem sum_filter_mem_card (e : E) (g : ℕ → ℝ) :
    ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T), g T.card =
      ∑ i ∈ range (Fintype.card E - 1 + 1),
        ((Fintype.card E - 1).choose i : ℝ) * g (1 + i) := by
  have h : univ.filter (fun T : Finset E => e ∈ T) = univ.filter (fun T => {e} ⊆ T) := by
    simp only [singleton_subset_iff]
  rw [h, sum_superset_card, card_singleton]

/-! ### Proposition 3.3 -/

omit [Fintype E] [DecidableEq E] in
theorem isInvariant_of_le' {G G' : Subgroup (Equiv.Perm E)} (h : G ≤ G') (f : Finset E → ℝ)
    (hf : IsInvariant G' f) : IsInvariant G f :=
  fun σ hσ S => hf σ (h hσ) S

omit [Fintype E] [DecidableEq E] in
theorem permSet_permSet (σ τ : Equiv.Perm E) (T : Finset E) :
    permSet σ (permSet τ T) = permSet (σ * τ) T := by
  unfold permSet
  rw [map_map]
  congr 1

omit [Fintype E] [DecidableEq E] in
theorem permSet_one (T : Finset E) : permSet 1 T = T := by
  ext x
  simp [permSet, Equiv.Perm.one_symm]

theorem permSet_inv_permSet (σ : Equiv.Perm E) (S : Finset E) :
    permSet σ⁻¹ (permSet σ S) = S := by
  rw [permSet_permSet, inv_mul_cancel, permSet_one]

theorem permSet_permSet_inv (σ : Equiv.Perm E) (S : Finset E) :
    permSet σ (permSet σ⁻¹ S) = S := by
  rw [permSet_permSet, mul_inv_cancel, permSet_one]

omit [Fintype E] [DecidableEq E] in
theorem permSet_subset_permSet (σ : Equiv.Perm E) {A B : Finset E} :
    permSet σ A ⊆ permSet σ B ↔ A ⊆ B := by
  unfold permSet
  exact map_subset_map

theorem mem_orbit {G : Subgroup (Equiv.Perm E)} {T U : Finset E} :
    U ∈ orbit G T ↔ ∃ σ ∈ G, permSet σ T = U := by
  classical
  unfold orbit
  rw [mem_filter]
  simp only [mem_univ, true_and]

theorem self_mem_orbit (G : Subgroup (Equiv.Perm E)) (T : Finset E) : T ∈ orbit G T :=
  mem_orbit.2 ⟨1, G.one_mem, permSet_one T⟩

theorem card_of_mem_orbit {G : Subgroup (Equiv.Perm E)} {T U : Finset E} (h : U ∈ orbit G T) :
    U.card = T.card := by
  obtain ⟨σ, _, rfl⟩ := mem_orbit.1 h
  exact card_permSet σ T

theorem orbit_eq_of_mem {G : Subgroup (Equiv.Perm E)} {T U : Finset E} (h : U ∈ orbit G T) :
    orbit G U = orbit G T := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbit.1 h
  ext V
  rw [mem_orbit, mem_orbit]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ * σ, G.mul_mem hτ hσ, (permSet_permSet τ σ T).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨τ * σ⁻¹, G.mul_mem hτ (G.inv_mem hσ), ?_⟩
    rw [permSet_permSet, mul_assoc, inv_mul_cancel, mul_one]

theorem permSet_mem_orbit {G : Subgroup (Equiv.Perm E)} {T U : Finset E} (h : U ∈ orbit G T)
    {σ : Equiv.Perm E} (hσ : σ ∈ G) : permSet σ U ∈ orbit G T := by
  obtain ⟨τ, hτ, rfl⟩ := mem_orbit.1 h
  exact mem_orbit.2 ⟨σ * τ, G.mul_mem hσ hτ, (permSet_permSet σ τ T).symm⟩

theorem mem_orbitsUpTo {G : Subgroup (Equiv.Perm E)} {k : ℕ} {O : Finset (Finset E)} :
    O ∈ orbitsUpTo G k ↔ ∃ T : Finset E, (1 ≤ T.card ∧ T.card ≤ k) ∧ orbit G T = O := by
  unfold orbitsUpTo
  simp only [mem_image, mem_filter, mem_univ, true_and]

theorem card_of_mem_orbitsUpTo {G : Subgroup (Equiv.Perm E)} {k : ℕ} {O : Finset (Finset E)}
    (hO : O ∈ orbitsUpTo G k) {T : Finset E} (hT : T ∈ O) : 1 ≤ T.card ∧ T.card ≤ k := by
  obtain ⟨T₀, h₀, rfl⟩ := mem_orbitsUpTo.1 hO
  rw [card_of_mem_orbit hT]
  exact h₀

theorem orbitCount_empty {G : Subgroup (Equiv.Perm E)} {k : ℕ} {O : Finset (Finset E)}
    (hO : O ∈ orbitsUpTo G k) : orbitCount O ∅ = 0 := by
  unfold orbitCount
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro T hT hsub
  have h1 := (card_of_mem_orbitsUpTo hO hT).1
  rw [subset_empty.1 hsub, card_empty] at h1
  omega

theorem orbitCount_permSet {G : Subgroup (Equiv.Perm E)} {k : ℕ} {O : Finset (Finset E)}
    (hO : O ∈ orbitsUpTo G k) {σ : Equiv.Perm E} (hσ : σ ∈ G) (S : Finset E) :
    orbitCount O (permSet σ S) = orbitCount O S := by
  obtain ⟨T₀, -, rfl⟩ := mem_orbitsUpTo.1 hO
  unfold orbitCount
  congr 1
  refine card_nbij' (permSet σ⁻¹) (permSet σ) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq] at hT ⊢
    refine ⟨permSet_mem_orbit hT.1 (G.inv_mem hσ), ?_⟩
    rw [← permSet_inv_permSet σ S, permSet_subset_permSet]
    exact hT.2
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq] at hT ⊢
    exact ⟨permSet_mem_orbit hT.1 hσ, (permSet_subset_permSet σ).2 hT.2⟩
  · intro T _
    exact permSet_permSet_inv σ T
  · intro T _
    exact permSet_inv_permSet σ T

omit [Fintype E] in
theorem orbitCount_eq_sum (O : Finset (Finset E)) (S : Finset E) :
    orbitCount O S = ∑ R ∈ S.powerset, if R ∈ O then (1 : ℝ) else 0 := by
  unfold orbitCount
  rw [sum_boole]
  congr 2
  ext R
  simp only [mem_filter, mem_powerset]
  exact and_comm

theorem mobius_orbitCount (O : Finset (Finset E)) (T : Finset E) :
    mobius (orbitCount O) T = if T ∈ O then 1 else 0 :=
  (congrFun (mobius_unique' (orbitCount O) (fun R => if R ∈ O then (1 : ℝ) else 0)
    (orbitCount_eq_sum O)) T).symm

omit [Fintype E] [DecidableEq E] in
theorem mobius_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → Finset E → ℝ)
    (T : Finset E) : mobius (∑ i ∈ s, c i • v i) T = ∑ i ∈ s, c i * mobius (v i) T := by
  unfold mobius
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun R _ => by ring))

omit [Fintype E] [DecidableEq E] in
theorem mobius_zero (T : Finset E) : mobius (0 : Finset E → ℝ) T = 0 := by
  simp [mobius]

theorem invariant_dimension' (G : Subgroup (Equiv.Perm E)) (k : ℕ) :
    (∀ f : Finset E → ℝ, (f ∅ = 0 ∧ IsInvariant G f ∧ HasOrderAtMost f k) ↔
      f ∈ Submodule.span ℝ
        (Set.range fun O : orbitsUpTo G k => orbitCount (O : Finset (Finset E)))) ∧
    Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun O : orbitsUpTo G k => orbitCount (O : Finset (Finset E)))) =
      (orbitsUpTo G k).card := by
  -- a representative of each orbit
  have hrep : ∀ O : orbitsUpTo G k, ∃ T : Finset E, (1 ≤ T.card ∧ T.card ≤ k) ∧
      orbit G T = (O : Finset (Finset E)) := fun O => mem_orbitsUpTo.1 O.2
  let rep : orbitsUpTo G k → Finset E := fun O => (hrep O).choose
  have hrep_spec : ∀ O : orbitsUpTo G k, orbit G (rep O) = (O : Finset (Finset E)) :=
    fun O => (hrep O).choose_spec.2
  have hrep_mem : ∀ O : orbitsUpTo G k, rep O ∈ (O : Finset (Finset E)) := by
    intro O
    rw [← hrep_spec O]
    exact self_mem_orbit G (rep O)
  -- two orbits that share a member are equal
  have hdisj : ∀ O O' : orbitsUpTo G k, rep O ∈ (O' : Finset (Finset E)) → O' = O := by
    intro O O' h
    obtain ⟨T₁, -, h₁⟩ := mem_orbitsUpTo.1 O'.2
    have h' : rep O ∈ orbit G T₁ := by rw [h₁]; exact h
    apply Subtype.ext
    rw [← h₁, ← orbit_eq_of_mem h', hrep_spec O]
  refine ⟨fun f => ⟨fun ⟨hf0, hfi, hfo⟩ => ?_, fun hf => ?_⟩, ?_⟩
  · -- the class is contained in the span
    have hμ := (isInvariant_iff_mobius' G f).1 hfi
    have hconst : ∀ O : orbitsUpTo G k, ∀ T ∈ (O : Finset (Finset E)),
        mobius f T = mobius f (rep O) := by
      intro O T hT
      rw [← hrep_spec O] at hT
      obtain ⟨σ, hσ, rfl⟩ := mem_orbit.1 hT
      exact hμ σ hσ (rep O)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun O => mobius f (rep O), ?_⟩
    funext S
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- each orbit contributes the sum of the coefficients of its members below `S`
    have h1 : ∀ O : orbitsUpTo G k, mobius f (rep O) * orbitCount (O : Finset (Finset E)) S =
        ∑ T ∈ (O : Finset (Finset E)), mobius f T * (if T ⊆ S then 1 else 0) := by
      intro O
      unfold orbitCount
      rw [← sum_boole, mul_sum]
      exact sum_congr rfl (fun T hT => by rw [hconst O T hT])
    rw [sum_congr rfl (fun O _ => h1 O),
      sum_coe_sort (orbitsUpTo G k)
        (fun O => ∑ T ∈ O, mobius f T * (if T ⊆ S then 1 else 0))]
    -- regroup by orbits
    have hfib : ∀ O ∈ orbitsUpTo G k,
        (univ.filter fun T : Finset E => 1 ≤ T.card ∧ T.card ≤ k).filter
          (fun T => orbit G T = O) = O := by
      intro O hO
      obtain ⟨T₀, h₀, rfl⟩ := mem_orbitsUpTo.1 hO
      ext T
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨-, hT⟩
        rw [← hT]
        exact self_mem_orbit G T
      · intro hT
        exact ⟨card_of_mem_orbit hT ▸ h₀, orbit_eq_of_mem hT⟩
    have hmaps : ∀ T ∈ univ.filter (fun T : Finset E => 1 ≤ T.card ∧ T.card ≤ k),
        orbit G T ∈ orbitsUpTo G k := by
      intro T hT
      exact mem_orbitsUpTo.2 ⟨T, (mem_filter.1 hT).2, rfl⟩
    have h2 : ∑ O ∈ orbitsUpTo G k, ∑ T ∈ O, mobius f T * (if T ⊆ S then (1 : ℝ) else 0) =
        ∑ O ∈ orbitsUpTo G k, ∑ T ∈ (univ.filter fun T : Finset E =>
          1 ≤ T.card ∧ T.card ≤ k).filter (fun T => orbit G T = O),
            mobius f T * (if T ⊆ S then (1 : ℝ) else 0) :=
      sum_congr rfl (fun O hO => by rw [hfib O hO])
    rw [h2, sum_fiberwise_of_maps_to hmaps]
    -- add the subsets outside the range `1 ≤ |T| ≤ k`, whose coefficients vanish
    rw [sum_subset (filter_subset _ univ)]
    · rw [mobius_inversion' f S]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      congr 1
      ext T
      simp [mem_powerset]
    · intro T _ hT
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_le] at hT
      rcases hT with hT | hT
      · rw [Nat.lt_one_iff, card_eq_zero] at hT
        rw [hT, mobius_empty, hf0, zero_mul]
      · rw [hfo T hT, zero_mul]
  · -- the span is contained in the class
    rw [Submodule.mem_span_range_iff_exists_fun] at hf
    obtain ⟨c, rfl⟩ := hf
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_eq_zero (fun O _ => by rw [orbitCount_empty O.2, mul_zero])
    · intro σ hσ S
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl (fun O _ => by rw [orbitCount_permSet O.2 hσ])
    · intro T hT
      rw [mobius_sum_smul]
      refine sum_eq_zero (fun O _ => ?_)
      rw [mobius_orbitCount]
      have : T ∉ (O : Finset (Finset E)) := fun h => by
        have := (card_of_mem_orbitsUpTo O.2 h).2
        omega
      rw [ite_eq_right this, mul_zero]
  · -- the orbit counts are linearly independent
    have hli : LinearIndependent ℝ
        (fun O : orbitsUpTo G k => orbitCount (O : Finset (Finset E))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg O
      have h := congrArg (fun F => mobius F (rep O)) hg
      simp only [mobius_sum_smul, mobius_zero, mobius_orbitCount] at h
      rw [Fintype.sum_eq_single O] at h
      · rw [ite_eq_left (hrep_mem O), mul_one] at h
        exact h
      · intro O' hO'
        have : rep O ∉ (O' : Finset (Finset E)) := fun h' => hO' (hdisj O O' h')
        rw [ite_eq_right this, mul_zero]
    rw [finrank_span_eq_card hli]
    simp

/-! ### The interaction constant (Section 4.2, Corollary 4.4) -/

theorem sum_interaction' (f : Finset E → ℝ) (e : E) :
    ∑ e' ∈ univ.erase e, ∑ T ∈ univ.filter (fun T => e ∈ T ∧ e' ∈ T), |mobius f T| =
      ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| := by
  rw [sum_comm' (s := univ.erase e) (t := fun e' => univ.filter (fun T => e ∈ T ∧ e' ∈ T))
    (s' := fun T => T.erase e) (t' := univ.filter (fun T => e ∈ T))
    (fun e' T => by simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]; tauto)]
  refine sum_congr rfl (fun T hT => ?_)
  have he : e ∈ T := (mem_filter.1 hT).2
  rw [sum_const, card_erase_of_mem he, nsmul_eq_mul, Nat.cast_sub (one_le_card.2 ⟨e, he⟩),
    Nat.cast_one]

theorem interaction_le' (f : Finset E → ℝ) (n : ℕ) (hn : 2 * Fintype.card E ≤ n ^ 2)
    (C : ℝ) (hC : 0 ≤ C)
    (hμ : ∀ T : Finset E, 2 ≤ T.card → |mobius f T| ≤ C / (n : ℝ) ^ (2 * (T.card - 1)))
    (e : E) :
    ∑ T ∈ univ.filter (fun T => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T| ≤
      Real.sqrt (Real.exp 1) / 2 * C := by
  have hm1 : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e⟩
  have hn2 : 0 < n ^ 2 := Nat.pos_of_ne_zero (fun h => by rw [h] at hn; omega)
  have hN : (0 : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hn2
  have hmN : (Fintype.card E : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have : (2 * Fintype.card E : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hn
    linarith
  -- the bound on one size class
  have key : ∀ l : ℕ, ((Fintype.card E - 1).choose (l + 1) : ℝ) *
      (((l : ℝ) + 1) * (C / (n : ℝ) ^ (2 * (l + 1)))) ≤ C / 2 * ((1 / 2) ^ l / (l ! : ℝ)) := by
    intro l
    have hc : ((Fintype.card E - 1).choose (l + 1) : ℝ) ≤
        ((n : ℝ) ^ 2 / 2) ^ (l + 1) / ((l + 1)! : ℝ) := by
      calc ((Fintype.card E - 1).choose (l + 1) : ℝ)
          ≤ ((Fintype.card E - 1 : ℕ) : ℝ) ^ (l + 1) / ((l + 1)! : ℝ) :=
            Nat.choose_le_pow_div (l + 1) (Fintype.card E - 1)
        _ ≤ ((n : ℝ) ^ 2 / 2) ^ (l + 1) / ((l + 1)! : ℝ) := by
            gcongr
            calc ((Fintype.card E - 1 : ℕ) : ℝ) ≤ (Fintype.card E : ℝ) := by
                  exact_mod_cast Nat.sub_le _ 1
              _ ≤ (n : ℝ) ^ 2 / 2 := hmN
    have hpow : (n : ℝ) ^ (2 * (l + 1)) = ((n : ℝ) ^ 2) ^ (l + 1) := pow_mul _ 2 (l + 1)
    have hfact : ((l + 1)! : ℝ) = ((l : ℝ) + 1) * (l ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have hlf : (l ! : ℝ) ≠ 0 := by positivity
    have hN0 : (n : ℝ) ^ 2 ≠ 0 := hN.ne'
    have hn0' : (n : ℝ) ≠ 0 := fun h => hN0 (by rw [h]; ring)
    rw [hpow]
    calc ((Fintype.card E - 1).choose (l + 1) : ℝ) *
          (((l : ℝ) + 1) * (C / ((n : ℝ) ^ 2) ^ (l + 1)))
        ≤ ((n : ℝ) ^ 2 / 2) ^ (l + 1) / ((l + 1)! : ℝ) *
          (((l : ℝ) + 1) * (C / ((n : ℝ) ^ 2) ^ (l + 1))) := by gcongr
      _ = C / 2 * ((1 / 2) ^ l / (l ! : ℝ)) := by
          rw [hfact]
          simp only [div_pow, one_pow]
          field_simp
          ring
  calc ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T), ((T.card : ℝ) - 1) * |mobius f T|
      ≤ ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T),
          ((T.card : ℝ) - 1) * (C / (n : ℝ) ^ (2 * (T.card - 1))) := by
        refine sum_le_sum (fun T hT => ?_)
        have he : e ∈ T := (mem_filter.1 hT).2
        have h1 : 1 ≤ T.card := card_pos.2 ⟨e, he⟩
        rcases Nat.lt_or_ge T.card 2 with h | h
        · have h' : T.card = 1 := by omega
          simp [h']
        · have h1' : (1 : ℝ) ≤ T.card := by exact_mod_cast h1
          exact mul_le_mul_of_nonneg_left (hμ T h) (by linarith)
    _ = ∑ i ∈ range (Fintype.card E - 1 + 1), ((Fintype.card E - 1).choose i : ℝ) *
          ((((1 + i : ℕ) : ℝ) - 1) * (C / (n : ℝ) ^ (2 * (1 + i - 1)))) :=
        sum_filter_mem_card e (fun j => ((j : ℝ) - 1) * (C / (n : ℝ) ^ (2 * (j - 1))))
    _ = ∑ l ∈ range (Fintype.card E - 1), ((Fintype.card E - 1).choose (l + 1) : ℝ) *
          ((((1 + (l + 1) : ℕ) : ℝ) - 1) * (C / (n : ℝ) ^ (2 * (1 + (l + 1) - 1)))) +
        ((Fintype.card E - 1).choose 0 : ℝ) *
          ((((1 + 0 : ℕ) : ℝ) - 1) * (C / (n : ℝ) ^ (2 * (1 + 0 - 1)))) :=
        sum_range_succ' _ _
    _ ≤ ∑ l ∈ range (Fintype.card E - 1), C / 2 * ((1 / 2) ^ l / (l ! : ℝ)) := by
        have h0 : ((Fintype.card E - 1).choose 0 : ℝ) *
            ((((1 + 0 : ℕ) : ℝ) - 1) * (C / (n : ℝ) ^ (2 * (1 + 0 - 1)))) = 0 := by simp
        rw [h0, add_zero]
        refine sum_le_sum (fun l _ => ?_)
        have e1 : 1 + (l + 1) - 1 = l + 1 := by omega
        have e2 : ((1 + (l + 1) : ℕ) : ℝ) - 1 = (l : ℝ) + 1 := by push_cast; ring
        rw [e1, e2]
        exact key l
    _ = C / 2 * ∑ l ∈ range (Fintype.card E - 1), (1 / 2 : ℝ) ^ l / (l ! : ℝ) := by
        rw [mul_sum]
    _ ≤ C / 2 * Real.exp (1 / 2) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by norm_num) _
    _ = Real.sqrt (Real.exp 1) / 2 * C := by
        rw [Real.exp_half]
        ring

/-! ### Shapley values under symmetry (Corollary 5.4) -/

theorem shapley_symmetric' (f : Finset E → ℝ) (μ : ℕ → ℝ) (hμ : ∀ T, mobius f T = μ T.card)
    (e : E) :
    shapley f e = ∑ j ∈ Icc 1 (Fintype.card E),
      μ j / j * ((Fintype.card E - 1).choose (j - 1) : ℝ) := by
  have hm : 1 ≤ Fintype.card E := Fintype.card_pos_iff.2 ⟨e⟩
  rw [shapley_eq_sum_mobius']
  simp only [hμ]
  rw [sum_filter_mem_card e (fun n => μ n / (n : ℝ))]
  refine sum_nbij' (fun i => 1 + i) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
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

theorem sum_filter_mem_permSet (σ : Equiv.Perm E) (e : E) (g : Finset E → ℝ) :
    ∑ T ∈ univ.filter (fun T : Finset E => σ e ∈ T), g T =
      ∑ T ∈ univ.filter (fun T : Finset E => e ∈ T), g (permSet σ T) := by
  rw [sum_filter, sum_filter]
  symm
  refine Fintype.sum_equiv σ.finsetCongr _ _ (fun T => ?_)
  have h : σ.finsetCongr T = permSet σ T := by
    simp [Equiv.finsetCongr_apply, permSet]
  simp only [h]
  simp [permSet]

theorem shapley_permSet (G : Subgroup (Equiv.Perm E)) (f : Finset E → ℝ) (hf : IsInvariant G f)
    (σ : Equiv.Perm E) (hσ : σ ∈ G) (e : E) : shapley f (σ e) = shapley f e := by
  have hμ := (isInvariant_iff_mobius' G f).1 hf
  rw [shapley_eq_sum_mobius', shapley_eq_sum_mobius', sum_filter_mem_permSet]
  exact sum_congr rfl (fun T _ => by rw [hμ σ hσ T, card_permSet])

theorem sum_shapley (f : Finset E → ℝ) : ∑ e, shapley f e = f univ - f ∅ := by
  simp only [shapley_eq_sum_mobius']
  rw [sum_comm' (s := univ) (t := fun e => univ.filter (fun T : Finset E => e ∈ T))
    (s' := fun T => T) (t' := univ) (fun e T => by simp)]
  have h : ∀ T : Finset E, ∑ _e ∈ T, mobius f T / (T.card : ℝ) =
      mobius f T - if T = ∅ then mobius f ∅ else 0 := by
    intro T
    rw [sum_const, nsmul_eq_mul]
    by_cases hT : T = ∅
    · subst hT
      simp
    · have hne : (T.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (card_ne_zero.2 (nonempty_iff_ne_empty.2 hT))
      rw [ite_eq_right hT, sub_zero, mul_div_assoc', mul_div_cancel_left₀ _ hne]
  rw [sum_congr rfl (fun T _ => h T), sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _),
    mobius_empty, ← powerset_univ, ← mobius_inversion' f univ]

theorem shapley_of_transitive' (G : Subgroup (Equiv.Perm E))
    (hG : ∀ e e' : E, ∃ σ ∈ G, σ e = e') (f : Finset E → ℝ) (hf : IsInvariant G f)
    (h0 : f ∅ = 0) (e : E) :
    shapley f e = f univ / Fintype.card E := by
  have hconst : ∀ e', shapley f e' = shapley f e := by
    intro e'
    obtain ⟨σ, hσ, rfl⟩ := hG e e'
    exact shapley_permSet G f hf σ hσ e
  have hsum := sum_shapley f
  rw [sum_congr rfl (fun e' _ => hconst e'), sum_const, card_univ, nsmul_eq_mul, h0,
    sub_zero] at hsum
  have hm : (Fintype.card E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨e⟩).ne'
  rw [eq_div_iff hm, ← hsum, mul_comm]

/-! ### The multilinear extension (Section 5.1) -/

theorem sum_superset_weight (x : E → ℝ) (T : Finset E) :
    ∑ S ∈ univ.filter (fun S => T ⊆ S), (∏ e ∈ S, x e) * ∏ e ∈ univ \ S, (1 - x e) =
      ∏ e ∈ T, x e := by
  rw [sum_superset_eq T (fun S => (∏ e ∈ S, x e) * ∏ e ∈ univ \ S, (1 - x e))]
  have h1 : ∀ R ∈ (univ \ T).powerset,
      (∏ e ∈ T ∪ R, x e) * ∏ e ∈ univ \ (T ∪ R), (1 - x e) =
        (∏ e ∈ T, x e) * ((∏ e ∈ R, x e) * ∏ e ∈ (univ \ T) \ R, (1 - x e)) := by
    intro R hR
    have hd : Disjoint T R := disjoint_sdiff.mono_right (mem_powerset.1 hR)
    have hs : univ \ (T ∪ R) = (univ \ T) \ R := by
      ext g
      simp only [mem_sdiff, mem_univ, mem_union, true_and]
      tauto
    rw [prod_union hd, hs, mul_assoc]
  rw [sum_congr rfl h1, ← mul_sum, ← prod_add]
  simp

theorem multilinearExt_eq_sum_mobius' (f : Finset E → ℝ) (x : E → ℝ) :
    multilinearExt f x = ∑ T : Finset E, mobius f T * ∏ e ∈ T, x e := by
  unfold multilinearExt
  calc ∑ S : Finset E, ((∏ e ∈ S, x e) * ∏ e ∈ univ \ S, (1 - x e)) * f S
      = ∑ S : Finset E, ∑ T ∈ S.powerset,
          ((∏ e ∈ S, x e) * ∏ e ∈ univ \ S, (1 - x e)) * mobius f T := by
        refine sum_congr rfl (fun S _ => ?_)
        rw [← mul_sum, ← mobius_inversion' f S]
    _ = ∑ T : Finset E, ∑ S ∈ univ.filter (fun S => T ⊆ S),
          ((∏ e ∈ S, x e) * ∏ e ∈ univ \ S, (1 - x e)) * mobius f T :=
        sum_comm' (fun S T => by simp [mem_powerset])
    _ = ∑ T : Finset E, mobius f T * ∏ e ∈ T, x e := by
        refine sum_congr rfl (fun T _ => ?_)
        rw [← sum_mul, sum_superset_weight, mul_comm]

/-! ### The exact partition function (Proposition 6.3) -/

theorem partitionFunction_symmetric' (f : Finset E → ℝ) (μ : ℕ → ℝ)
    (hμ : ∀ T, mobius f T = μ T.card) :
    partitionFunction f = ∑ s ∈ range (Fintype.card E + 1),
      ((Fintype.card E).choose s : ℝ) *
        Real.exp (-∑ j ∈ range (s + 1), μ j * (s.choose j : ℝ)) := by
  have hf : f = ofCard (fun s => ∑ j ∈ range (s + 1), μ j * (s.choose j : ℝ)) := by
    funext S
    rw [mobius_inversion' f S]
    simp only [hμ, ofCard]
    rw [sum_powerset_apply_card μ (x := S)]
    exact sum_congr rfl (fun j _ => by rw [nsmul_eq_mul, mul_comm])
  rw [hf, partitionFunction_ofCard]

end KOrderRandomGraphs
