module

public import KOrderRandomGraphs.Symmetry
public import KOrderRandomGraphs.Gibbs
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.BigOperators

public section

/-!
# Fully edge-symmetric models: mixtures of `G(n, M)`
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem card_filter_card_eq (s : ℕ) :
    (univ.filter (fun S : Finset E => S.card = s)).card = (Fintype.card E).choose s := by
  rw [← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ]

theorem partitionFunction_ofCard (φ : ℕ → ℝ) :
    partitionFunction (ofCard (E := E) φ) =
      ∑ t ∈ range (Fintype.card E + 1), ((Fintype.card E).choose t : ℝ) * Real.exp (-φ t) := by
  unfold partitionFunction ofCard
  have := sum_powerset_apply_card (fun n => Real.exp (-φ n)) (x := (univ : Finset E))
  simp only [powerset_univ, card_univ, nsmul_eq_mul] at this
  exact this

theorem mixture_representation' (φ : ℕ → ℝ) (s : ℕ) (hs : s ≤ Fintype.card E) :
    sizeWeight (ofCard (E := E) φ) s =
        ((Fintype.card E).choose s : ℝ) * Real.exp (-φ s) /
          ∑ t ∈ range (Fintype.card E + 1), ((Fintype.card E).choose t : ℝ) * Real.exp (-φ t) ∧
      ∀ S : Finset E, S.card = s →
        gibbs (ofCard φ) S = sizeWeight (ofCard (E := E) φ) s / ((Fintype.card E).choose s : ℝ) := by
  have hw : sizeWeight (ofCard (E := E) φ) s =
      ((Fintype.card E).choose s : ℝ) * (Real.exp (-φ s) / partitionFunction (ofCard (E := E) φ)) := by
    unfold sizeWeight
    rw [sum_congr rfl (g := fun _ => Real.exp (-φ s) / partitionFunction (ofCard (E := E) φ)),
      sum_const, card_filter_card_eq, nsmul_eq_mul]
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    simp [gibbs, ofCard, hS]
  have hc : ((Fintype.card E).choose s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hs).ne'
  refine ⟨?_, fun S hS => ?_⟩
  · rw [hw, partitionFunction_ofCard]
    ring
  · rw [hw, mul_div_cancel_left₀ _ hc]
    simp [gibbs, ofCard, hS]

theorem mobius_ofCard' (φ : ℕ → ℝ) (T : Finset E) :
    mobius (ofCard φ) T =
      ∑ i ∈ range (T.card + 1), (-1 : ℝ) ^ (T.card - i) * (T.card.choose i : ℝ) * φ i := by
  unfold mobius ofCard
  have := sum_powerset_apply_card (fun n => (-1 : ℝ) ^ (T.card - n) * φ n) (x := T)
  simp only [nsmul_eq_mul] at this
  rw [this]
  refine sum_congr rfl (fun i _ => ?_)
  ring

theorem hasOrderAtMost_ofCard_iff' (φ : ℕ → ℝ) (k : ℕ) :
    HasOrderAtMost (ofCard (E := E) φ) k ↔
      ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧ ∀ s ≤ Fintype.card E, φ s = q.eval (s : ℝ) := by
  constructor
  · intro hk
    have hinv : IsInvariant ⊤ (ofCard (E := E) φ) :=
      (isInvariant_top_iff' _).2 ⟨φ, fun S => rfl⟩
    obtain ⟨μ, -, hμ⟩ := edgeExchangeable_collapse' _ hinv k hk
    refine ⟨∑ j ∈ range (k + 1), Polynomial.C (μ j / (j.factorial : ℝ)) * descPochhammer ℝ j,
      ?_, fun s hs => ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [descPochhammer_natDegree]
      exact Nat.lt_succ_iff.mp (mem_range.mp hj)
    · obtain ⟨S, hS⟩ := (powersetCard_nonempty (n := s) (s := (univ : Finset E))).2
        (by rw [card_univ]; exact hs)
      have hSc := (mem_powersetCard.1 hS).2
      have := hμ S
      simp only [ofCard, hSc] at this
      rw [this, Polynomial.eval_finset_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose]
      have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      push_cast
      field_simp
  · rintro ⟨q, hq, hφ⟩ T hT
    rw [mobius_ofCard']
    have hTm : T.card ≤ Fintype.card E := card_le_univ T
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := q) (n := T.card)
      (by omega)) 0
    rw [fwdDiff_iter_eq_sum_shift] at hz
    simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one] at hz
    rw [← hz]
    refine sum_congr rfl (fun i hi => ?_)
    rw [hφ i (by have := mem_range.mp hi; omega), zsmul_eq_mul]
    push_cast
    ring

/-! ### The edge covariance identity -/

theorem gibbs_permSet (f : Finset E → ℝ) (hf : IsInvariant ⊤ f) (σ : Equiv.Perm E)
    (S : Finset E) : gibbs f (permSet σ S) = gibbs f S := by
  simp [gibbs, hf σ (Subgroup.mem_top σ) S]

theorem expect_permSet (f : Finset E → ℝ) (hf : IsInvariant ⊤ f) (σ : Equiv.Perm E)
    (h : Finset E → ℝ) : expect f (fun S => h (permSet σ S)) = expect f h := by
  unfold expect
  refine Fintype.sum_equiv σ.finsetCongr _ _ (fun S => ?_)
  have : σ.finsetCongr S = permSet σ S := by
    simp [Equiv.finsetCongr_apply, permSet]
  rw [this, gibbs_permSet f hf]

theorem expect_mem (φ : ℕ → ℝ) (x e : E) :
    expect (ofCard φ) (fun S => if x ∈ S then 1 else 0) =
      expect (ofCard φ) (fun S => if e ∈ S then 1 else 0) := by
  have hinv : IsInvariant ⊤ (ofCard (E := E) φ) := (isInvariant_top_iff' _).2 ⟨φ, fun S => rfl⟩
  rw [← expect_permSet _ hinv (Equiv.swap e x)]
  congr 1
  funext S
  simp only [permSet, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]

theorem expect_pair (φ : ℕ → ℝ) {e e' x y : E} (hne : e ≠ e') (hxy : x ≠ y) :
    expect (ofCard φ) (fun S => if x ∈ S ∧ y ∈ S then 1 else 0) =
      expect (ofCard φ) (fun S => if e ∈ S ∧ e' ∈ S then 1 else 0) := by
  have hinv : IsInvariant ⊤ (ofCard (E := E) φ) := (isInvariant_top_iff' _).2 ⟨φ, fun S => rfl⟩
  set z := Equiv.swap e x e' with hz
  have hzx : z ≠ x := by
    intro h
    rw [hz] at h
    have : Equiv.swap e x e' = Equiv.swap e x e := by rw [h, Equiv.swap_apply_left]
    exact hne ((Equiv.swap e x).injective this).symm
  let σ : Equiv.Perm E := (Equiv.swap e x).trans (Equiv.swap z y)
  have hσe : σ e = x := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hzx.symm hxy
  have hσe' : σ e' = y := by
    simp only [σ, Equiv.trans_apply, ← hz, Equiv.swap_apply_left]
  have h1 : σ.symm x = e := by rw [Equiv.symm_apply_eq, hσe]
  have h2 : σ.symm y = e' := by rw [Equiv.symm_apply_eq, hσe']
  rw [← expect_permSet _ hinv σ]
  congr 1
  funext S
  simp only [permSet, mem_map_equiv, h1, h2]

theorem expect_sum (f : Finset E → ℝ) {ι : Type*} (s : Finset ι) (g : ι → Finset E → ℝ) :
    expect f (fun S => ∑ i ∈ s, g i S) = ∑ i ∈ s, expect f (g i) := by
  unfold expect
  simp only [mul_sum]
  exact sum_comm

theorem card_eq_sum_indicator (S : Finset E) :
    (S.card : ℝ) = ∑ x, if x ∈ S then (1 : ℝ) else 0 := by
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

theorem expect_card (φ : ℕ → ℝ) (e : E) :
    expect (ofCard (E := E) φ) (fun S => (S.card : ℝ)) =
      (Fintype.card E : ℝ) * expect (ofCard φ) (fun S => if e ∈ S then (1 : ℝ) else 0) := by
  simp_rw [card_eq_sum_indicator]
  rw [expect_sum]
  simp_rw [expect_mem φ _ e]
  simp

theorem expect_card_sq (φ : ℕ → ℝ) (e e' : E) (hne : e ≠ e') :
    expect (ofCard (E := E) φ) (fun S => (S.card : ℝ) ^ 2) =
      (Fintype.card E : ℝ) * expect (ofCard φ) (fun S => if e ∈ S then (1 : ℝ) else 0) +
        (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1) *
          expect (ofCard φ) (fun S => if e ∈ S ∧ e' ∈ S then (1 : ℝ) else 0) := by
  set p1 := expect (ofCard φ) (fun S => if e ∈ S then (1 : ℝ) else 0)
  set p2 := expect (ofCard φ) (fun S => if e ∈ S ∧ e' ∈ S then (1 : ℝ) else 0)
  have hxy : ∀ x y : E, expect (ofCard φ) (fun S => if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0) =
      p2 + if x = y then p1 - p2 else 0 := by
    intro x y
    by_cases h : x = y
    · subst h
      simp only [and_self, ite_true]
      rw [expect_mem φ x e]
      ring
    · simp only [h, ite_false, add_zero]
      exact expect_pair φ hne h
  have hS : ∀ S : Finset E, (S.card : ℝ) ^ 2 =
      ∑ x, ∑ y, if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0 := by
    intro S
    rw [card_eq_sum_indicator, sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
  simp_rw [hS]
  rw [expect_sum]
  simp_rw [expect_sum, hxy, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul]
  ring

theorem edge_covariance' (φ : ℕ → ℝ) (e e' : E) (hne : e ≠ e') :
    let f : Finset E → ℝ := ofCard φ
    let m : ℝ := Fintype.card E
    let mean : ℝ := expect f fun S => (S.card : ℝ)
    let var : ℝ := expect f (fun S => (S.card : ℝ) ^ 2) - mean ^ 2
    let pbar : ℝ := mean / m
    expect f (fun S => if e ∈ S ∧ e' ∈ S then 1 else 0) - pbar ^ 2 =
      (var - m * pbar * (1 - pbar)) / (m * (m - 1)) := by
  intro f m mean var pbar
  have hm2 : (2 : ℝ) ≤ m := by
    have : 1 < Fintype.card E := Fintype.one_lt_card_iff.2 ⟨e, e', hne⟩
    simp only [m]
    exact_mod_cast this
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  simp only [pbar, var, mean, f, m] at hm0 hm1 ⊢
  rw [expect_card_sq φ e e' hne, expect_card φ e]
  field_simp
  ring
