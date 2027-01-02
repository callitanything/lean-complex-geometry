module

import ComplexGeometry.LineBundle.Section.TwistedField
import ComplexGeometry.Manifold.VectorField.RelatedVelocity
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Untwisting local velocities on a local biholomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι) (V : ι → X → E)
  {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y] {q : Y → X}

/-- First transport the fields in each frame, then contract with the chosen
trivialization on the covering space. No global choice of sheets is needed. -/
theorem exists_field_of_trivial_pullback
    (hq : IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ q)
    (ht : (L.pullback hq.contMDiff).IsTrivial)
    (hV : ∀ i x, x ∈ L.domain i → IsHolomorphicVectorFieldAt (V i) x)
    (hg : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
      V j x = (L.factor i j x)⁻¹ • V i x)
    (hn : ∀ i x, x ∈ L.domain i → V i x ≠ 0) :
    ∃ W : Y → F, (∀ y, IsHolomorphicVectorFieldAt W y) ∧ ∀ y, W y ≠ 0 := by
  have he (i : ι) (y : Y) : ∃ w, modelDifferential F E q y w = V i (q y) :=
    ((hq y).mfderivToContinuousLinearEquiv (by simp)).surjective _
  choose W hw using he
  apply (L.pullback hq.contMDiff).exists_field_of_trivial W ht
  · exact fun i y hy ↦ isHolomorphicVectorFieldAt_of_related (hq y) (hV i _ hy)
      (Eventually.of_forall (hw i))
  · intro i j y hi hj
    have hinj : Injective (modelDifferential F E q y) :=
      ((hq y).mfderivToContinuousLinearEquiv (by simp)).injective
    apply hinj
    rw [map_smul,hw,hw]
    exact hg i j _ hi hj
  · intro i y hy h
    apply hn i (q y) hy
    rw [← hw,h,map_zero]

end ComplexGeometry.LineCocycle
