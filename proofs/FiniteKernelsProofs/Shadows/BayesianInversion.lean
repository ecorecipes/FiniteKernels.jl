import FiniteKernelsProofs.Finite.Inversion

/-!
# SA-Pass shadow module: exact Bayesian inversion and disintegration

Claim `fk.bayesian-inversion`, from `invertKernel_nonneg`, `invertKernel_normalised_of_pos`,
`invertKernel_eq_zero`, `evidence_comp_invertKernel`, `disintegration_jointState`,
`invertKernel_comp`, and `invertKernel_idK`. The shadows unfold `evidence`, `comp`,
`jointState`, and `idK` directly so every claim about sub-stochasticity, prior recovery,
diagrammatic disintegration, contravariance, and identity inversion is pinned to the
underlying finite sums.
-/

set_option autoImplicit false

namespace FiniteKernelsProofs.Shadows.BayesianInversion

open FiniteKernelsProofs.Finite FiniteKernelsProofs.Finite.Kernel

/-- The seven Bayesian inversion theorems from `Finite/Inversion.lean`, restated abstractly. -/
abbrev Candidate : Prop :=
  (∀ (X Y : Type) [Fintype X] (p : State X) (k : Kernel X Y),
      Nonneg p → Nonneg k → Nonneg (invertKernel p k)) ∧
  (∀ (X Y : Type) [Fintype X] (p : State X) (k : Kernel X Y) (y : Y),
      evidence p k () y ≠ 0 → ∑ x, invertKernel p k y x = 1) ∧
  (∀ (X Y : Type) [Fintype X] (p : State X) (k : Kernel X Y) (y : Y),
      evidence p k () y = 0 → ∀ x, invertKernel p k y x = 0) ∧
  (∀ (X Y : Type) [Fintype X] [Fintype Y] (p : State X) (k : Kernel X Y),
      Nonneg p → Stochastic k → comp (evidence p k) (invertKernel p k) = p) ∧
  (∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (p : State X) (k : Kernel X Y),
      Nonneg p → Nonneg k →
        comp (jointState (evidence p k) (invertKernel p k)) (swap Y X) = jointState p k) ∧
  (∀ (X Y Z : Type) [Fintype X] [Fintype Y] (p : State X) (k : Kernel X Y) (l : Kernel Y Z),
      Nonneg p → Nonneg k →
        invertKernel p (comp k l) = comp (invertKernel (evidence p k) l) (invertKernel p k)) ∧
  (∀ (X : Type) [Fintype X] [DecidableEq X] (p : State X) (x : X),
      p () x ≠ 0 → ∀ x', invertKernel p (idK X) x x' = idK X x x')

/-- Sub-stochasticity of the Bayesian inverse: entries are nonnegative, positive-evidence
columns sum to one, and zero-evidence columns are identically zero. -/
abbrev Shadow1 : Prop :=
  (∀ (X Y : Type) [Fintype X] (p : State X) (k : Kernel X Y),
      (∀ u x, 0 ≤ p u x) → (∀ x y, 0 ≤ k x y) → ∀ y x, 0 ≤ invertKernel p k y x) ∧
  (∀ (X Y : Type) [Fintype X] (p : State X) (k : Kernel X Y) (y : Y),
      (∑ x, p () x * k x y) ≠ 0 → ∑ x, invertKernel p k y x = 1) ∧
  (∀ (X Y : Type) [Fintype X] (p : State X) (k : Kernel X Y) (y : Y),
      (∑ x, p () x * k x y) = 0 → ∀ x, invertKernel p k y x = 0)

/-- Prior recovery: pushing the evidence marginal through the Bayesian inverse recovers the
prior entrywise for every nonnegative prior and stochastic channel. -/
abbrev Shadow2 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (p : State X) (k : Kernel X Y),
    Nonneg p → Stochastic k → ∀ x : X,
      ∑ y, (∑ x', p () x' * k x' y) * invertKernel p k y x = p () x

/-- Exact diagrammatic disintegration: copying the evidence marginal, applying the inverse
on the second wire, and swapping reproduces the copy-and-apply joint state everywhere. -/
abbrev Shadow3 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (p : State X) (k : Kernel X Y),
    Nonneg p → Nonneg k →
      comp (comp (comp (comp p k) (copy Y)) (tensor (idK Y) (invertKernel p k))) (swap Y X) =
        comp (comp p (copy X)) (tensor (idK X) k)

/-- Contravariant functoriality on composites and identity inversion on the support of the
prior, written entrywise. -/
abbrev Shadow4 : Prop :=
  (∀ (X Y Z : Type) [Fintype X] [Fintype Y] (p : State X) (k : Kernel X Y) (l : Kernel Y Z),
      Nonneg p → Nonneg k → ∀ z x,
        invertKernel p (comp k l) z x =
          ∑ y, invertKernel (comp p k) l z y * invertKernel p k y x) ∧
  (∀ (X : Type) [Fintype X] [DecidableEq X] (p : State X) (x : X),
      p () x ≠ 0 → ∀ x', invertKernel p (idK X) x x' = if x' = x then 1 else 0)

theorem forward1 : Candidate → Shadow1 := fun h =>
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem forward2 : Candidate → Shadow2 := by
  intro h X Y _ _ p k hp hk x
  have heq := congrFun (congrFun (h.2.2.2.1 X Y p k hp hk) ()) x
  exact heq

theorem forward3 : Candidate → Shadow3 := fun h => h.2.2.2.2.1

theorem forward4 : Candidate → Shadow4 := by
  intro h
  refine ⟨?_, ?_⟩
  · intro X Y Z _ _ p k l hp hk z x
    exact congrFun (congrFun (h.2.2.2.2.2.1 X Y Z p k l hp hk) z) x
  · intro X _ _ p x hx x'
    simpa [idK_apply] using h.2.2.2.2.2.2 X p x hx x'

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_, h3, ?_, ?_⟩
  · intro X Y _ _ p k hp hk
    funext u x
    cases u
    exact h2 X Y p k hp hk x
  · intro X Y Z _ _ p k l hp hk
    funext z x
    exact h4.1 X Y Z p k l hp hk z x
  · intro X _ _ p x hx x'
    simpa [idK_apply] using h4.2 X p x hx x'

/-- SA-Pass anchor: the cited theorems in `Finite/Inversion.lean` prove `Candidate` as stated. -/
theorem anchor : Candidate :=
  ⟨fun _ _ _ _ _ hp hk => invertKernel_nonneg hp hk,
   fun _ _ _ p k _ hy => invertKernel_normalised_of_pos p k hy,
   fun _ _ _ p k _ hy x => invertKernel_eq_zero p k hy x,
   fun _ _ _ _ _ _ hp hk => evidence_comp_invertKernel hp hk,
   fun _ _ _ _ _ _ _ _ hp hk => disintegration_jointState hp hk,
   fun _ _ _ _ _ _ _ l hp hk => invertKernel_comp hp hk l,
   fun _ _ _ p _ hx x' => invertKernel_idK p hx x'⟩

end FiniteKernelsProofs.Shadows.BayesianInversion
