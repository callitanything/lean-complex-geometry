module

public import ComplexGeometryHRR.MetricCotangentPullbackIsoDirect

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

omit [T2Space X] [CompactSpace X] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
theorem metricCotangentPullbackIso_apply :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (H r) V
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    ∀ (x : X) (v : HT x)
      (w : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ ⊗[ℂ] V x),
      (metricCotangentPullbackIsoDirect (P := P) b g δ e).linearEquiv ⟨x, v⟩
        ((metricGlobalIso (P := P) b g δ e).linearEquiv x w) = w := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := modelTopology (H r) V
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  let := modelTopology F D
  dsimp only
  intro x v w
  let q : C(Z, _) := ⟨metricCotangentHomeomorph b g, (metricCotangentHomeomorph b g).continuous⟩
  let pc : C(_, X) := cotangentProjection (n := n * 2) (M := X)
  change ((metricGlobalIso (P := P) b g δ e).linearEquiv x).symm
    ((pullbackCompIso (E := D) pc q).linearEquiv ⟨x, v⟩
      ((metricGlobalIso (P := P) b g δ e).linearEquiv x w)) = w
  rw [pullbackCompIso_apply, LinearEquiv.symm_apply_apply]

end IndexInterop
