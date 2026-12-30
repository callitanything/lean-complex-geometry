module

public import ComplexGeometryHRR.MetricCotangentPoint

@[expose] public section

/-! The actual Dolbeault boundary commutes with the metric comparison
and the Clifford operation for the same Hermitian metric. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle Matrix
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry ComplexGeometry.DolParityCoordinates ComplexGeometry.DolbeaultSymbol ComplexGeometry.FrechetOperator
open scoped Bundle Manifold TensorProduct ComplexOrder ContDiff
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace exteriorTopology
  exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback tensorTopology isFiniteRank_tensor
  coreFiberNorm coreFiberNormedSpace coreNorm coreNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric) {ke ko : ℕ}
  (ee : EuclideanSpace ℂ (Fin ke) ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r 0)
  (eo : EuclideanSpace ℂ (Fin ko) ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r 1)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "Ev" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i) ee)
local notation "Od" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)
local notation "p" => (cotangentProjection (n := n * 2) (M := X) : _ → X)
local notation "K" => cotangentZeroSet (n := n * 2) (M := X)

local notation "Z" => TotalSpace Unit HT
omit [T2Space X] [CompactSpace X] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
/-- The pullback boundary is the original boundary at the real metric dual. -/
theorem metric_pulled_boundary_apply :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := modelTopology (EuclideanSpace ℂ (Fin ke)) Ev
    letI := modelTopology (EuclideanSpace ℂ (Fin ko)) Od
    let q : C(Z, _) := ⟨metricCotangentHomeomorph b g, (metricCotangentHomeomorph b g).continuous⟩
    ∀ (U : RelativeTriple (p *ᵖ Ev) (p *ᵖ Od) Kᶜ)
      (x : X) (w : HT x) (hw : (metricCotangentHomeomorph b g ⟨x, w⟩) ∈ Kᶜ)
      (t : TangentSpace 𝓘(ℝ, W) x) (ht : t ≠ 0)
      (_heq : t = (realToHolomorphic b x).symm w) (v : Ev x),
      (U.pullback q).linearEquiv ⟨⟨x, w⟩, hw⟩ v =
        U.linearEquiv (flatPunctured b g x t ht) v := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := modelTopology (EuclideanSpace ℂ (Fin ke)) Ev
  let := modelTopology (EuclideanSpace ℂ (Fin ko)) Od
  dsimp only
  intro U x w hw t ht heq v
  let q : C(Z, _) := ⟨metricCotangentHomeomorph b g, (metricCotangentHomeomorph b g).continuous⟩
  rw [RelativeTriple.pullback_apply]
  have hz : (⟨q ⟨x, w⟩, hw⟩ : (Kᶜ : Set _)) = flatPunctured b g x t ht := by
    apply Subtype.ext
    exact (metricCotangentHomeomorph_apply b g x w).trans
      (congrArg (fun z ↦ (⟨x, (interleavedMetric b g).inner x z⟩ :
        CotangentTotalSpace (n := n * 2) (M := X))) heq.symm)
  rw [hz]

end IndexInterop
