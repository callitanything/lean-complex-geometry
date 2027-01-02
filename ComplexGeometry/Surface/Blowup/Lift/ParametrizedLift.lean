module

import ComplexGeometry.Surface.Blowup.Lift.GluingLifts
import ComplexGeometry.AnalyticSet.AnalyticLoci
import ComplexGeometry.Manifold.Modification.ProperDominant
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransformSupport
import ComplexGeometry.Surface.Blowup.Transform.Arc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Strict transforms of parametrized curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [PreconnectedSpace B] {f : B → X} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)
  (hn : ∃ y, f y ≠ a)

include hf hn in
theorem dense_off_center : Dense {y | f y ≠ a} := by
  have hs : IsAnalyticSubset E ({a} : Set X) :=
    isAnalyticSubset_of_closed_discrete isClosed_singleton (finite_singleton _).isDiscrete
  apply (hs.preimage hf).dense_compl
  obtain ⟨y,hy⟩ := hn
  exact fun h ↦ hy (show y ∈ f ⁻¹' {a} by rw [h]; trivial)

include hf hn in
theorem existsUnique_curveLift :
    ∃! g : B → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ g ∧ blowdown e a ∘ g = f :=
  existsUnique_lift_of_germs e a (dense_off_center a hf hn)
    fun b ↦ exists_lift_germ e a (hf b)

/-- The unique lift of a curve with image not contained in the center. -/
def curveLift : B → PointBlowup e a :=
  (existsUnique_curveLift e a hf hn).choose

theorem contMDiff_curveLift :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (curveLift e a hf hn) :=
  (existsUnique_curveLift e a hf hn).choose_spec.1.1

theorem blowdown_curveLift (b : B) :
    blowdown e a (curveLift e a hf hn b) = f b :=
  congrFun (existsUnique_curveLift e a hf hn).choose_spec.1.2 b

theorem curveLift_of_ne {b : B} (hb : f b ≠ a) :
    curveLift e a hf hn b = lift e a (f b) := by
  rw [← blowdown_curveLift e a hf hn b] at hb ⊢
  exact (PointReplacement.lift_base hb).symm

theorem strictTransformSet_range :
    strictTransformSet e a (range f) = closure (range (curveLift e a hf hn)) := by
  let V := {y | f y ≠ a}
  have h : blowdown e a ⁻¹' (range f \ {a}) = curveLift e a hf hn '' V := by
    ext p
    constructor
    · rintro ⟨⟨b,hb⟩,hnp⟩
      have hn' : f b ≠ a := hb.symm ▸ (show blowdown e a p ≠ a from hnp)
      refine ⟨b,hn',?_⟩
      rw [curveLift_of_ne e a hf hn hn',hb]
      exact PointReplacement.lift_base hnp
    · rintro ⟨b,hb,rfl⟩
      rw [mem_preimage,blowdown_curveLift]
      exact ⟨mem_range_self b,hb⟩
  rw [strictTransformSet,h]
  apply Subset.antisymm (closure_mono (image_subset_range _ _))
  apply closure_minimal _ isClosed_closure
  have he := image_closure_subset_closure_image (s := V) (contMDiff_curveLift e a hf hn).continuous
  rwa [show closure V = univ from (dense_off_center a hf hn).closure_eq,image_univ] at he

theorem range_curveLift [CompactSpace B] :
    range (curveLift e a hf hn) = strictTransformSet e a (range f) := by
  rw [strictTransformSet_range e a hf hn,
    (isCompact_range (contMDiff_curveLift e a hf hn).continuous).isClosed.closure_eq]

end PointBlowup

end ComplexGeometry
