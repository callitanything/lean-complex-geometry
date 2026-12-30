module

public import ComplexGeometryHRR.BundleLocalIso
public import AtiyahSinger.Topology.SupportTensorAction

@[expose] public section

/-! The local metric comparisons glue to a global isomorphism of the actual
exterior/coefficient and Dolbeault bundles. -/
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
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology isFiniteRank_tensor
  coreFiberNorm coreFiberNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) (g : Fundamental.Metric b)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (δ : ZMod 2)
  (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
def metricGlobalIso :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    Iso (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ ⊗[ℂ] V x) D := by
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  letI := modelTopology (H r) V
  letI := coefficient_finite P
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  letI := modelTopology F D
  letI : FiberBundle F D := (productCore b P 0 (degree δ.val) e).fiberBundle
  letI : VectorBundle ℂ F D := (productCore b P 0 (degree δ.val) e).vectorBundle
  letI := isFiniteRank_model F D
  let U : X → TopologicalSpace.Opens X := fun i ↦ (fixedDisplay b P i).base
  let q (x : X) := displayPointIso b g δ e x x (fixedDisplay_mem b P x)
  let l (i : X) : Iso ((Subtype.val : U i → X) *ᵖ
      (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ ⊗[ℂ] V x))
        ((Subtype.val : U i → X) *ᵖ D) :=
    (pullbackTensorIso (E := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ)
      (F := V) (⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, X))).trans
        (displayBundleIso (P := P) b δ e g i)
  have hq (i : X) (x : U i) : (l i).linearEquiv x = q x.val := by
    change (displayBundleIso (P := P) b δ e g i).linearEquiv x = _
    rw [displayBundleIso_eq_point (P := P) b g δ e i x]
    exact displayPointIso_overlap b g δ e i x.val x.val x.property (fixedDisplay_mem b P x.val)
  exact isoOfPullbackCover U (fixedDisplay_cover b P) q l hq
