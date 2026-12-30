module

public import ComplexGeometryHRR.MetricCotangentPullbackRead

@[expose] public section

/-! Pulling the global comparison to holomorphic tangent retains the
original fibers and the same metric. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas ComplexGeometry.DolParityCoordinates
open ComplexGeometry.FrechetOperator
open scoped Bundle Manifold ContDiff TensorProduct
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology isFiniteRank_tensor
  coreFiberNorm coreFiberNormedSpace t2Space_cotangent locallyCompactSpace_cotangent

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) (g : Fundamental.Metric b) (δ : ZMod 2)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)
local notation "Z" => TotalSpace Unit HT
local notation "p" => (cotangentProjection (n := n * 2) (M := X) : _ → X)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The same comparison with the pullback tensor factors displayed separately. -/
def metricCotangentTwistedIso :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    Iso ((metricCotangentHomeomorph b g : Z → _) *ᵖ (p *ᵖ D))
      (fun z : Z ↦ ((π Unit HT) *ᵖ (fun x ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (HT x)) δ)) z ⊗[ℂ] ((π Unit HT) *ᵖ V) z) := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  letI := modelTopology (H r) V
  letI := coefficient_finite P
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  letI := modelTopology F D
  letI := isFiniteRank_model F D
  let pr : C(Z, X) := ⟨π Unit HT, continuous_proj (E := HT)⟩
  exact (metricCotangentPullbackIsoDirect (P := P) b g δ e).trans
    (pullbackTensorIso (E := fun x ↦ CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (HT x)) δ) (F := V) pr)

end IndexInterop
