module

public import ComplexGeometryHRR.MetricBoundarySquare
public import ComplexGeometryHRR.RightThom
import AtiyahSinger.Geometry.CotangentSupport

@[expose] public section

/-! The cotangent comparison uses the real musical map of the same metric
and the actual real-to-holomorphic tangent homeomorphism. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open scoped Bundle Manifold ContDiff
attribute [local instance] holTangentNorm holTangentNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n : ℕ} {A : Atlas X} (b : A.Pure n) (g : Fundamental.Metric b)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

/-- From the actual holomorphic tangent total space to real cotangent. -/
def metricCotangentHomeomorph :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    TotalSpace Unit HT ≃ₜ CotangentTotalSpace (n := n * 2) (M := X) := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  exact (realHolomorphicTotal b).symm.trans (interleavedMetric b g).flatHomeomorph

omit [T2Space X] [CompactSpace X] in
theorem metricCotangentHomeomorph_apply_real :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    ∀ (x : X) (u : TangentSpace 𝓘(ℝ, W) x),
      metricCotangentHomeomorph b g ⟨x, realToHolomorphic b x u⟩ =
        ⟨x, (interleavedMetric b g).inner x u⟩ := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  intro x u
  change (interleavedMetric b g).flatHomeomorph
    ((realHolomorphicTotal b).symm ⟨x, realToHolomorphic b x u⟩) = _
  rw [← realHolomorphicTotal_apply b ⟨x, u⟩, Homeomorph.symm_apply_apply]
  rfl

end IndexInterop
