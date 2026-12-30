module

public import ComplexGeometryHRR.CotangentRegular
public import ANNS.ChapterIII.BundleOpenSections

@[expose] public section

/-! The pointwise covector equivalence identifies sections over every open set. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.HolomorphicDeRham
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold Filter
open scoped ContDiff Manifold Topology
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The same values are holomorphic sections on both sides, including over the empty set. -/
theorem cotangent_section_iff (U : Opens X) (f : U → E →L[ℂ] ℂ) :
    (Tangent.cotangent (pure E X e)).data.IsSection U
      (fun y ↦ covectorModelEquiv E e (f y)) ↔ f ∈ HolomorphicDeRham.sections E U := by
  let P := (Tangent.cotangent (pure E X e)).data
  have he : Presentation.extend (fun y : U ↦ covectorModelEquiv E e (f y)) =
      fun x ↦ covectorModelEquiv E e (HolomorphicDeRham.representative f x) := by
    funext x
    by_cases hx : x ∈ U
    · simp [Presentation.extend, HolomorphicDeRham.representative, hx]
    · simp [Presentation.extend, HolomorphicDeRham.representative, hx]
  rw [P.section_iff, he]
  change (∀ x ∈ U, P.Good (fun y ↦ covectorModelEquiv E e (representative f y)) x) ↔
    ∀ x ∈ U, RegularAt (representative f) x
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ covector_good_iff_regular E X e _ x

end IndexInterop
