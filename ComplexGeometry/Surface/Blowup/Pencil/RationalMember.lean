module

import ComplexGeometry.Surface.Blowup.Pencil.StrictFiber
import ComplexGeometry.Surface.Blowup.Lift.LiftImmersion
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransformSupport

/-!
# Recognizing the strict transform of a rational member off the base point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X]
  {ι : Type*} {H : LineCocycle E X ι} {s t : H.sections}
  {u : E ≃L[ℂ] ℂ × ℂ} {a : X} (D : PencilResolution u a s t)

/-- Equality with the fiber can be tested away from the exceptional divisor. -/
theorem fiber_eq_strictTransform_of_off_center (b : RiemannSphere) {S : Set X}
    (hs : ∀ y, blowdown u a y ≠ a → (D.projection y = b ↔ blowdown u a y ∈ S)) :
    D.projection ⁻¹' {b} = strictTransformSet u a S := by
  obtain ⟨v,w,_,_,_,hw,hf,he⟩ := D.exists_strict_member b
  rw [he,strictTransformSet,strictTransformSet]
  apply congrArg closure
  ext y
  change v.val (blowdown u a y) = 0 ∧ blowdown u a y ≠ a ↔
    blowdown u a y ∈ S ∧ blowdown u a y ≠ a
  refine and_congr_left fun hy ↦ ?_
  have hn := mt (exceptionalSection_zero_iff u a y).mp hy
  rw [← hw,mul_eq_zero,or_iff_left hn,← hs y hy]
  exact Set.ext_iff.mp hf y

theorem exists_rational_fiber_of_member (b : RiemannSphere)
    {i : RiemannSphere → X} (hi : IsEmbeddedRationalCurve E i)
    (hs : ∀ y, blowdown u a y ≠ a → (D.projection y = b ↔ blowdown u a y ∈ range i)) :
    ∃ j : RiemannSphere → PointBlowup u a, IsEmbeddedRationalCurve E j ∧
      range j = D.projection ⁻¹' {b} := by
  have hn : ∃ y, i y ≠ a := by
    by_contra! ht
    obtain ⟨z,w,hne⟩ := exists_pair_ne RiemannSphere
    exact hne (hi.embedding.injective ((ht z).trans (ht w).symm))
  exact ⟨curveLift u a hi.holomorphic hn,
    ⟨contMDiff_curveLift u a hi.holomorphic hn,
      isEmbedding_curveLift u a hi.holomorphic hn hi.embedding,
      fun z ↦ injective_mfderiv_curveLift u a hi.holomorphic hn (hi.immersion z)⟩,
    (range_curveLift u a hi.holomorphic hn).trans
      (D.fiber_eq_strictTransform_of_off_center b hs).symm⟩

end ComplexGeometry.PointBlowup.PencilResolution
