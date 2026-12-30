module

public import ComplexGeometryHRR.MetricConstantLinear

@[expose] public section

/-! A continuous local isomorphism between the actual exterior/coefficient
bundle and the Dolbeault product bundle. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityCoordinates
open scoped Bundle Manifold Topology TensorProduct
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (δ : ZMod 2) (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)

local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

def displayBundleIso (g : Fundamental.Metric b) (i : X) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    Iso (fun x : U ↦ ((f : U → X) *ᵖ
        (fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT y)) δ)) x ⊗[ℂ]
          ((f : U → X) *ᵖ V) x) ((f : U → X) *ᵖ D) := by
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := modelTopology (H r) V
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  letI := modelTopology F D
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let Q := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ
  letI := modelTopology Q (Bundle.Trivial U Q)
  letI := modelTopology (H r) (Bundle.Trivial U (H r))
  letI := modelTopology F (Bundle.Trivial U F)
  let d := Classical.choose (display_metric_exterior_family (P := P) b g i δ)
  let c := displayCoefficientIso (P := P) b i
  let o := displayDolbeaultIso (P := P) b δ e i
  let k := constantTensorIso (Y := U) (constantDisplayLinear δ e)
  exact (d.symm.tensor c).trans (k.trans o.symm)
