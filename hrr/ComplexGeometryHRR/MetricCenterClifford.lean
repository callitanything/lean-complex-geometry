module

public import ComplexGeometryHRR.MetricCenterParity
public import AtiyahSinger.Topology.HermitianFixedRankModel

@[expose] public section

/-! Clifford multiplication in the actual Hermitian tangent metric agrees
with the normalized Euclidean operation at the display center. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle Matrix
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Bundle Manifold TensorProduct ComplexOrder
attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) (g : Fundamental.Metric b)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem center_normal_clifford (x : X) (B : Mat n) (hB : pull (g.val x) B = 1) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    let h := tangentHermitian b g
    letI := h.fiberNormedAddCommGroup x
    letI := h.fiberInnerProductSpace x
    ∀ (u : HT x) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) 0),
      normalExterior B 1 (exteriorParityLinearEquiv
        ((trivializationAt (H n) HT x).linearEquivAt ℂ x ((fixedDisplay b P x).source (fixedDisplay_mem b P x))) 1
          (cliffordSymbolParity u 0 a)) =
      cliffordSymbolParity
        ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (B⁻¹ *ᵥ (tangentSpaceCastModel 𝓘(ℂ, H n) x u))) 0
          (normalExterior B 0 (exteriorParityLinearEquiv
            ((trivializationAt (H n) HT x).linearEquivAt ℂ x ((fixedDisplay b P x).source (fixedDisplay_mem b P x))) 0 a)) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let h := tangentHermitian b g
  let := h.fiberNormedAddCommGroup x
  let := h.fiberInnerProductSpace x
  dsimp only
  intro u a
  erw [center_exteriorParity (P := P) b x 1, center_exteriorParity (P := P) b x 0]
  exact normalExterior_clifford (g.val x) B (g.property.1 x) hB 0 u a
