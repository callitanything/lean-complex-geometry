module

public import ComplexGeometryHRR.MetricDisplayBundleIso
import AtiyahSinger.Topology.BundleTensor

@[expose] public section

/-! The continuous exterior family has the prescribed inverse on fibers. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Bundle Manifold Topology TensorProduct
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n) (g : Fundamental.Metric b)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

theorem display_exterior_family_inverse (i : X) (δ : ZMod 2) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    let U := (fixedDisplay b P i).base
    letI := modelTopology (H n) (Bundle.Trivial U (H n))
    let t := displayTangentMetricIso (P := P) b g i
    let Q := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ
    letI := modelTopology Q (Bundle.Trivial U Q)
    let d := Classical.choose (display_metric_exterior_family (P := P) b g i δ)
    ∀ (x : U) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x.val)) δ),
      ((d.linearEquiv x).symm a).val = ExteriorAlgebra.map (t.linearEquiv x).toLinearMap a.val := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let U := (fixedDisplay b P i).base
  let := modelTopology (H n) (Bundle.Trivial U (H n))
  let t := displayTangentMetricIso (P := P) b g i
  let Q := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ
  let := modelTopology Q (Bundle.Trivial U Q)
  let d := Classical.choose (display_metric_exterior_family (P := P) b g i δ)
  have hd := Classical.choose_spec (display_metric_exterior_family (P := P) b g i δ)
  dsimp only
  intro x a
  let a' : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ :=
    ⟨ExteriorAlgebra.map (t.linearEquiv x).toLinearMap a.val,
      exteriorMap_evenOdd (t.linearEquiv x).toLinearMap δ a.val a.property⟩
  have he : d.linearEquiv x a' = a := by
    apply Subtype.ext
    rw [hd]
    exact ((ExteriorAlgebra.leftInverse_map_iff
      (f := (t.linearEquiv x).toLinearMap) (g := (t.linearEquiv x).symm.toLinearMap)).mpr
        (fun v ↦ (t.linearEquiv x).symm_apply_apply v)) a.val
  exact congrArg Subtype.val ((d.linearEquiv x).symm_apply_eq.mpr he.symm)
