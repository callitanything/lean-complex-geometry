module

import ComplexGeometry.Surface.Resolution.Multiplicity.MultiplicityBound
import ComplexGeometry.Divisor.Equation.DivisorClosure
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The support and image of the strict transform
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

/-- Closure of the inverse image away from the center. -/
def strictTransformSet (S : Set X) : Set (PointBlowup e a) :=
  closure (blowdown e a ⁻¹' (S \ {a}))

omit [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] in
theorem image_strictTransformSet (S : Set X) :
    blowdown e a '' strictTransformSet e a S = closure (S \ {a}) := by
  have h := image_preimage_eq (S \ {a}) (surjective_blowdown e a)
  apply Set.Subset.antisymm
  · rw [strictTransformSet]
    exact (image_closure_subset_closure_image (continuous_blowdown e a)).trans
      (closure_mono h.subset)
  · apply closure_minimal _ ((isProperMap_blowdown e a).isClosedMap _ isClosed_closure)
    exact h.symm.subset.trans (image_mono subset_closure)

theorem strictTransform_zeroSet :
    {p | (strictTransform e a s hs).val p = 0} = strictTransformSet e a {x | s.val x = 0} := by
  rw [zeroSet_closure_of_finite (finrank_eq_two e).ge (finite_exceptional_intersection e a s hs)]
  unfold strictTransformSet
  congr 1
  ext p
  rw [range_exceptional]
  exact ⟨fun h ↦ ⟨(strictTransform_eq_zero_iff e a s hs h.2).mp h.1,h.2⟩,
    fun h ↦ ⟨(strictTransform_eq_zero_iff e a s hs h.2).mpr h.1,h.2⟩⟩

theorem image_strictTransform_zeroSet :
    blowdown e a '' {p | (strictTransform e a s hs).val p = 0} = {x | s.val x = 0} := by
  rw [strictTransform_zeroSet,image_strictTransformSet]
  exact (zeroSet_closure_of_finite (finrank_eq_two e).ge ((finite_singleton a).inter_of_left _)).symm

theorem exists_tangent_iff :
    (∃ b, (strictTransform e a s hs).val (exceptional e a b) = 0) ↔ s.val a = 0 := by
  change _ ↔ a ∈ {x | s.val x = 0}
  rw [← image_strictTransform_zeroSet e a s hs]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨exceptional e a b,hb,rfl⟩
  · rintro ⟨p,hp,hpa⟩
    have h : p ∈ range (exceptional e a) := by rw [range_exceptional]; exact hpa
    obtain ⟨b,rfl⟩ := h
    exact ⟨b,hp⟩

end PointBlowup

end ComplexGeometry
