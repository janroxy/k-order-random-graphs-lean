module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.Basic

public section

/-!
# Definitions

The definitions behind the statements of `Challenge.lean`, copied there verbatim so that
Comparator can check that both files use the same notions.
-/

namespace KOrderRandomGraphs

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The Möbius inversion of a set function on the Boolean lattice of subsets of `E`
(the paper's Section 2.2): `mobius f T = ∑_{R ⊆ T} (-1)^{|T| - |R|} f R`. -/
@[expose] def mobius (f : Finset E → ℝ) (T : Finset E) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * f R

/-- `f` has order at most `k`: its Möbius inversion vanishes on every subset with more
than `k` elements (the paper's Section 3.1). -/
@[expose] def HasOrderAtMost (f : Finset E → ℝ) (k : ℕ) : Prop :=
  ∀ T : Finset E, k < T.card → mobius f T = 0

/-- The partition function `Z_f = ∑_S exp(-f S)`. -/
@[expose] noncomputable def partitionFunction (f : Finset E → ℝ) : ℝ :=
  ∑ S : Finset E, Real.exp (-f S)

/-- The Gibbs measure of `f` (the paper's Definition 2.1): `P_f(S) = exp(-f S) / Z_f`. -/
@[expose] noncomputable def gibbs (f : Finset E → ℝ) (S : Finset E) : ℝ :=
  Real.exp (-f S) / partitionFunction f

/-- The image of a subset under a permutation of `E`. -/
@[expose] def permSet (σ : Equiv.Perm E) (S : Finset E) : Finset E :=
  S.map σ.toEmbedding

/-- `f` is invariant under a group `G` of permutations of `E`. With `E` the edges of `K_n`,
`G = ⊤` is full edge-exchangeability and the image of `S_n` is vertex symmetry. -/
@[expose] def IsInvariant (G : Subgroup (Equiv.Perm E)) (f : Finset E → ℝ) : Prop :=
  ∀ σ ∈ G, ∀ S : Finset E, f (permSet σ S) = f S

/-- Submodularity in lattice form: `f (A ∪ B) + f (A ∩ B) ≤ f A + f B`. -/
@[expose] def IsSubmodular (f : Finset E → ℝ) : Prop :=
  ∀ A B : Finset E, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- The elements that come before `e` in the ordering `σ`. -/
@[expose] def predecessors (σ : E ≃ Fin (Fintype.card E)) (e : E) : Finset E :=
  univ.filter fun x => σ x < σ e

/-- The Shapley value of `e` in the game `f`: the average, over all `|E|!` orderings of `E`,
of the marginal contribution of `e` to the set of its predecessors. -/
@[expose] noncomputable def shapley (f : Finset E → ℝ) (e : E) : ℝ :=
  ((Fintype.card E).factorial : ℝ)⁻¹ *
    ∑ σ : E ≃ Fin (Fintype.card E),
      (f (insert e (predecessors σ e)) - f (predecessors σ e))

/-- The set function `S ↦ φ |S|` determined by a function of the cardinality. -/
@[expose] def ofCard (φ : ℕ → ℝ) (S : Finset E) : ℝ :=
  φ S.card

/-- The total probability of the subsets of size `s` (the mixing weight `w(s)`). -/
@[expose] noncomputable def sizeWeight (f : Finset E → ℝ) (s : ℕ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset E => S.card = s), gibbs f S

/-- The expectation of `g(S)` under the Gibbs measure of `f`. -/
@[expose] noncomputable def expect (f : Finset E → ℝ) (g : Finset E → ℝ) : ℝ :=
  ∑ S : Finset E, gibbs f S * g S

open Classical in
/-- The orbit of a subset `T` under a group `G` of permutations of `E`. -/
@[expose] noncomputable def orbit (G : Subgroup (Equiv.Perm E)) (T : Finset E) :
    Finset (Finset E) :=
  univ.filter fun T' => ∃ σ ∈ G, permSet σ T = T'

/-- The `G`-orbits of the subsets of `E` with between `1` and `k` elements (the paper's
`Ω_1(G) ∪ ⋯ ∪ Ω_k(G)`). -/
@[expose] noncomputable def orbitsUpTo (G : Subgroup (Equiv.Perm E)) (k : ℕ) :
    Finset (Finset (Finset E)) :=
  (univ.filter fun T : Finset E => 1 ≤ T.card ∧ T.card ≤ k).image (orbit G)

/-- The orbit count `N_O(S)`: the number of members of `O` contained in `S`. -/
@[expose] def orbitCount (O : Finset (Finset E)) (S : Finset E) : ℝ :=
  ((O.filter fun T => T ⊆ S).card : ℝ)

/-- The multilinear extension of `f` (the paper's Definition 5.1): the expected value of
`f(S)` when each `e` is in `S` independently with probability `x e`. -/
@[expose] noncomputable def multilinearExt (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ S : Finset E, ((∏ e ∈ S, x e) * ∏ e ∈ univ \ S, (1 - x e)) * f S

/-- The partial derivative of `F` in the coordinate `e` at the point `x`. -/
@[expose] noncomputable def partialDeriv (e : E) (F : (E → ℝ) → ℝ) (x : E → ℝ) : ℝ :=
  deriv (fun t => F (Function.update x e t)) (x e)

/-- The mean-field free energy (the paper's Section 4.2):
`Φ(x) = F(x) + ∑_e (x_e log x_e + (1 - x_e) log (1 - x_e))`, with `F` the multilinear
extension of `f`. -/
@[expose] noncomputable def freeEnergy (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  multilinearExt f x - ∑ e, (Real.negMulLog (x e) + Real.negMulLog (1 - x e))

/-- The mean-field map `G(x)_e = ℓ(-∂F/∂x_e (x))`, with `ℓ(t) = (1 + e^{-t})⁻¹`
(the paper's Proposition 4.3). -/
@[expose] noncomputable def meanFieldMap (f : Finset E → ℝ) (x : E → ℝ) : E → ℝ :=
  fun e => (1 + Real.exp (partialDeriv e (multilinearExt f) x))⁻¹

end KOrderRandomGraphs
