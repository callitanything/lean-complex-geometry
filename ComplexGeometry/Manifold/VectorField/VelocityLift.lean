module

import ComplexGeometry.Manifold.VectorField.RelatedVelocity
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transport of nowhere vanishing holomorphic fields to an unramified cover
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {q : Y → X} {V : X → E} {W : Y → F}

theorem exists_nonzero_velocity_lift (hq : IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ q)
    (hv : ∀ y, IsHolomorphicVectorFieldAt V (q y)) (hn : ∀ y, V (q y) ≠ 0) :
    ∃ W : Y → F, (∀ y, IsHolomorphicVectorFieldAt W y) ∧ (∀ y, W y ≠ 0) ∧
      ∀ y, modelDifferential F E q y (W y) = V (q y) := by
  have hh (y : Y) : ∃ v : F, modelDifferential F E q y v = V (q y) :=
    ((hq y).mfderivToContinuousLinearEquiv (by simp)).surjective _
  choose W hW using hh
  refine ⟨W,fun y ↦ isHolomorphicVectorFieldAt_of_related (hq y) (hv y)
    (Eventually.of_forall hW),fun y h ↦ hn y ?_,hW⟩
  rw [← hW y,h,map_zero]

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ Y] in
/-- Differentiate the composite with a function on the base of the cover. -/
theorem velocity_comp_eq {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [TopologicalSpace B] [ChartedSpace D B] {p : X → B} {y : Y}
    (hq : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ q y)
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p (q y))
    (hr : modelDifferential F E q y (W y) = V (q y)) :
    modelDifferential F D (p ∘ q) y (W y) = modelDifferential E D p (q y) (V (q y)) := by
  rw [← hr]
  exact DFunLike.congr_fun (mfderiv_comp y (hp.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))) (W y)

end ComplexGeometry
