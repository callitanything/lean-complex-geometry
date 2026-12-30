module

public import ComplexGeometryHRR.MetricGlobalBoundaryReadOdd

@[expose] public section

/-! The centered tangent exterior frame is the canonical model frame. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Bundle Manifold TensorProduct
attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem center_exteriorParity (x : X) (δ : ZMod 2) :
    letI := b.charted
    letI := b.complex 1
    exteriorParityLinearEquiv
      ((trivializationAt (H n) HT x).linearEquivAt ℂ x ((fixedDisplay b P x).source (fixedDisplay_mem b P x))) δ =
      LinearEquiv.refl ℂ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ) := by
  let := b.charted
  let := b.complex 1
  erw [tangent_center_equiv (P := P) b x]
  apply LinearEquiv.ext
  intro a
  apply Subtype.ext
  change ExteriorAlgebra.map (tangentSpaceCastModel 𝓘(ℂ, H n) x).toLinearEquiv.toLinearMap a.val = a.val
  change ExteriorAlgebra.map LinearMap.id a.val = a.val
  rw [ExteriorAlgebra.map_id]
  rfl
