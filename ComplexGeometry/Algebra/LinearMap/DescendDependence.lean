module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Descending a relation after evaluation by separating functionals
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K W A ι T : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup A] [Module K A] [Fintype ι]

/-- For a relation with coefficients in any vector space, apply a
functional which detects one nonzero coefficient. The index set of
evaluations may be infinite. -/
theorem not_linearIndependent_of_evaluated_relation
    (ev : T → Dual K W) (hs : ∀ w, (∀ t, ev t w = 0) → w = 0)
    {v : ι → W} (c : ι → A) (hn : ∃ i, c i ≠ 0)
    (he : ∀ t, (∑ i, ev t (v i) • c i) = 0) :
    ¬ LinearIndependent K v := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨p,hp⟩ := Projective.exists_dual_ne_zero K hi
  apply Fintype.not_linearIndependent_iff.mpr
  refine ⟨fun j ↦ p (c j), hs _ (fun t ↦ ?_), i, hp⟩
  have h := congrArg p (he t)
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h ⊢
  simpa only [mul_comm] using h

end ComplexGeometry
