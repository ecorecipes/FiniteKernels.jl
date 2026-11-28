import FiniteKernelsProofs.Finite.Laws
import Mathlib.Tactic.FieldSimp

/-!
# FiniteKernelsProofs.Finite.Inversion

Exact Bayesian inversion (disintegration) of a finite kernel `k : Kernel X Y` against a state
`p : State X`, backing `invert_kernel(prior, channel)` in `FiniteKernels.jl`
(`src/composition.jl`, `test/test_laws.jl` testset `"invert_kernel (Bayesian inversion)"`).

## Conventions

* `evidence p k : State Y` is `comp p k`, the pushed-forward marginal `I → Y`.
* `jointState p k : State (X × Y)` is `comp (comp p (copy X)) (tensor (idK X) k)`, the
  copy-and-apply joint state `I → X ⊗ Y` with entry `P(x, y) = P(x) · P(y | x)`
  (**`jointState_apply`**).
* `invertKernel p k : Kernel Y X` is `fun y x => p () x * k x y / evidence p k () y`.
  In Lean `x / 0 = 0`, so every signal `y` of evidence probability zero receives the
  identically zero column (**`invertKernel_eq_zero`**), matching `invert_kernel`'s
  sub-stochastic `inverse` kernel in Julia.

## Headline results

* **`jointState_apply`**, **`marginal_jointState_fst`**, **`marginal_jointState_snd`**: the
  diagrammatic joint state has entries `p () x * k x y` and marginals `p` (for normalised `k`)
  and `evidence p k`.
* **`invertKernel_nonneg`**, **`invertKernel_normalised_of_pos`**,
  **`invertKernel_eq_zero`**: entries are nonnegative, positive-evidence columns sum to one,
  and zero-evidence columns are identically zero.
* **`evidence_comp_invertKernel`**: pushing the evidence through the inverse recovers `p`
  (`compose_kernel(evidence, inverse) == prior`) for nonnegative `p` and stochastic `k`.
* **`disintegration_jointState`**: reconstructing the joint state from `evidence` and
  `invertKernel` (via `copy` and `swap`) reproduces `jointState p k` exactly, including at
  zero-probability signals.
* **`invertKernel_comp`**: Bayesian inversion is contravariant on composites,
  `invertKernel p (comp k l) = comp (invertKernel (evidence p k) l) (invertKernel p k)`, at
  every evidence value whenever `p` and `k` are nonnegative.
* **`invertKernel_idK`**: inverting the identity kernel returns the identity on the support
  of `p`.

Not claimed: floating-point rounding or tolerance handling (`atol`) in `invert_kernel`, or
uniqueness of the inverse off the support of `evidence p k`.
-/

set_option autoImplicit false

namespace FiniteKernelsProofs.Finite.Kernel

open Finset

variable {X Y Z : Type}

/-! ### Definitions -/

/-- The pushed-forward evidence state `I → Y` (`evidence` in `invert_kernel`). -/
def evidence [Fintype X] (p : State X) (k : Kernel X Y) : State Y := comp p k

/-- The joint state `I → X ⊗ Y` formed by copying `p` and applying `k` to the second copy
(`joint` in `invert_kernel`). -/
def jointState [Fintype X] [DecidableEq X] (p : State X) (k : Kernel X Y) : State (X × Y) :=
  comp (comp p (copy X)) (tensor (idK X) k)

/-- The Bayesian inverse `Y → X` of `k` against `p` (`inverse` in `invert_kernel`):
`P(x | y) = P(x) P(y | x) / P(y)`, with identically zero columns where `P(y) = 0`. -/
noncomputable def invertKernel [Fintype X] (p : State X) (k : Kernel X Y) : Kernel Y X :=
  fun y x => p () x * k x y / evidence p k () y

@[simp] theorem evidence_apply [Fintype X] (p : State X) (k : Kernel X Y) (y : Y) :
    evidence p k () y = ∑ x, p () x * k x y := rfl

/-! ### Joint state and marginals -/

/-- The copy-and-apply joint state has entry `P(x, y) = P(x) · P(y | x)`. -/
theorem jointState_apply [Fintype X] [DecidableEq X] (p : State X) (k : Kernel X Y)
    (x : X) (y : Y) : jointState p k () (x, y) = p () x * k x y := by
  change ∑ xy : X × X, comp p (copy X) () xy * tensor (idK X) k xy (x, y) = p () x * k x y
  rw [Fintype.sum_prod_type]
  simp only [comp_copy_apply, tensor_apply, idK_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro x₂ _ hx₂
      simp [Ne.symm hx₂]
    · simp
  · intro x₁ _ hx₁
    apply Finset.sum_eq_zero
    intro x₂ _
    simp [Ne.symm hx₁]
  · simp

/-- Marginalising `jointState p k` over `Y` recovers `p` when `k` is normalised. -/
theorem marginal_jointState_fst [Fintype X] [Fintype Y] [DecidableEq X] (p : State X)
    {k : Kernel X Y} (hk : Normalised k) (x : X) :
    ∑ y, jointState p k () (x, y) = p () x := by
  simp only [jointState_apply, ← Finset.mul_sum, hk x, mul_one]

/-- Marginalising `jointState p k` over `X` yields `evidence p k`. -/
theorem marginal_jointState_snd [Fintype X] [DecidableEq X] (p : State X) (k : Kernel X Y)
    (y : Y) : ∑ x, jointState p k () (x, y) = evidence p k () y := by
  simp only [jointState_apply, evidence_apply]

theorem evidence_nonneg [Fintype X] {p : State X} (hp : Nonneg p) {k : Kernel X Y}
    (hk : Nonneg k) : Nonneg (evidence p k) :=
  hp.comp hk

theorem evidence_normalised [Fintype X] [Fintype Y] {p : State X} (hp : Normalised p)
    {k : Kernel X Y} (hk : Normalised k) : Normalised (evidence p k) :=
  hp.comp hk

theorem jointState_stochastic [Fintype X] [Fintype Y] [DecidableEq X] {p : State X}
    (hp : Stochastic p) {k : Kernel X Y} (hk : Stochastic k) : Stochastic (jointState p k) :=
  (hp.comp (Stochastic.ofFun _)).comp ((Stochastic.ofFun _).tensor hk)

/-! ### Properties of `invertKernel` -/

/-- Every entry of `invertKernel p k` is nonnegative for nonnegative `p` and `k`. -/
theorem invertKernel_nonneg [Fintype X] {p : State X} (hp : Nonneg p) {k : Kernel X Y}
    (hk : Nonneg k) : Nonneg (invertKernel p k) := fun y x =>
  div_nonneg (mul_nonneg (hp () x) (hk x y)) (evidence_nonneg hp hk () y)

/-- A signal of evidence probability zero receives the identically zero column. -/
theorem invertKernel_eq_zero [Fintype X] (p : State X) (k : Kernel X Y) {y : Y}
    (hy : evidence p k () y = 0) (x : X) : invertKernel p k y x = 0 := by
  unfold invertKernel
  rw [hy, div_zero]

/-- Every positive-evidence column of `invertKernel p k` sums to one. -/
theorem invertKernel_normalised_of_pos [Fintype X] (p : State X) (k : Kernel X Y) {y : Y}
    (hy : evidence p k () y ≠ 0) : ∑ x, invertKernel p k y x = 1 := by
  unfold invertKernel
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hy

/-- Multiplying the inverse column by the evidence probability recovers the joint entry,
including when the evidence probability is zero. -/
theorem evidence_mul_invertKernel [Fintype X] {p : State X} (hp : Nonneg p) {k : Kernel X Y}
    (hk : Nonneg k) (y : Y) (x : X) :
    evidence p k () y * invertKernel p k y x = p () x * k x y := by
  by_cases hy : evidence p k () y = 0
  · have hnn : ∀ x' ∈ Finset.univ, 0 ≤ p () x' * k x' y := fun x' _ =>
      mul_nonneg (hp () x') (hk x' y)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hy x (Finset.mem_univ x)
    rw [hy, zero_mul, h0]
  · unfold invertKernel
    exact mul_div_cancel₀ _ hy

/-- Pushing the evidence state through the Bayesian inverse recovers the prior:
`compose_kernel(evidence, inverse) == prior`. -/
theorem evidence_comp_invertKernel [Fintype X] [Fintype Y] {p : State X} (hp : Nonneg p)
    {k : Kernel X Y} (hk : Stochastic k) :
    comp (evidence p k) (invertKernel p k) = p := by
  funext u x
  cases u
  simp only [comp_apply]
  rw [Finset.sum_congr rfl fun y _ => evidence_mul_invertKernel hp hk.1 y x, ← Finset.mul_sum,
    hk.2 x, mul_one]

/-- Disintegration law: rebuilding the joint state from `evidence p k` and `invertKernel p k`
(and swapping `Y × X` back to `X × Y`) equals `jointState p k` everywhere. -/
theorem disintegration_jointState [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : State X} (hp : Nonneg p) {k : Kernel X Y} (hk : Nonneg k) :
    comp (jointState (evidence p k) (invertKernel p k)) (swap Y X) = jointState p k := by
  rw [swap, comp_ofEquiv_right]
  funext u xy
  cases u
  rcases xy with ⟨x, y⟩
  change jointState (evidence p k) (invertKernel p k) () (y, x) = jointState p k () (x, y)
  rw [jointState_apply, jointState_apply]
  exact evidence_mul_invertKernel hp hk y x

/-- Contravariant composition of Bayesian inverses:
`invertKernel p (comp k l) = comp (invertKernel (evidence p k) l) (invertKernel p k)`,
holding at every evidence value `z` (including probability zero) for nonnegative `p` and `k`. -/
theorem invertKernel_comp [Fintype X] [Fintype Y] {p : State X} (hp : Nonneg p)
    {k : Kernel X Y} (hk : Nonneg k) (l : Kernel Y Z) :
    invertKernel p (comp k l) = comp (invertKernel (evidence p k) l) (invertKernel p k) := by
  funext z x
  have hev : evidence (evidence p k) l () z = evidence p (comp k l) () z := by
    unfold evidence
    rw [comp_assoc]
  have hterm : ∀ y, invertKernel (evidence p k) l z y * invertKernel p k y x =
      p () x * (k x y * l y z) / evidence p (comp k l) () z := by
    intro y
    unfold invertKernel
    rw [hev]
    by_cases hy : evidence p k () y = 0
    · have hnn : ∀ x' ∈ Finset.univ, 0 ≤ p () x' * k x' y := fun x' _ =>
        mul_nonneg (hp () x') (hk x' y)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hy x (Finset.mem_univ x)
      rw [hy, div_zero, mul_zero, ← mul_assoc, h0, zero_mul, zero_div]
    · rw [div_mul_div_comm,
        show evidence p k () y * l y z * (p () x * k x y) =
          p () x * (k x y * l y z) * evidence p k () y by ring,
        mul_div_mul_right _ _ hy]
  simp only [comp_apply]
  rw [Finset.sum_congr rfl fun y _ => hterm y]
  unfold invertKernel
  simp only [div_eq_mul_inv, comp_apply, Finset.mul_sum, Finset.sum_mul]

/-- Inverting the identity kernel returns the identity on every state in the support of `p`. -/
theorem invertKernel_idK [Fintype X] [DecidableEq X] (p : State X) {x : X} (hx : p () x ≠ 0)
    (x' : X) : invertKernel p (idK X) x x' = idK X x x' := by
  have hev : evidence p (idK X) () x = p () x := by
    unfold evidence
    rw [comp_idK]
  unfold invertKernel
  rw [hev, idK_apply, idK_apply]
  by_cases h : x' = x
  · subst h
    simp [div_self hx]
  · simp [h, Ne.symm h]

end FiniteKernelsProofs.Finite.Kernel
