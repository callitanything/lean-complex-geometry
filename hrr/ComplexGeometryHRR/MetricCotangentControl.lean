module

public import ComplexGeometryHRR.MetricCotangentHomeomorph
public import AtiyahSinger.Geometry.CotangentSupport

@[expose] public section

/-! The musical homeomorphism preserves the base and the zero control. -/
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
local notation "K" => cotangentZeroSet (n := n * 2) (M := X)

omit [T2Space X] [CompactSpace X] in
theorem metricCotangentHomeomorph_base :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    ∀ z : TotalSpace Unit HT, (metricCotangentHomeomorph b g z).proj = z.proj := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  rintro ⟨x, v⟩
  let u := (realToHolomorphic b x).symm v
  have hv : realToHolomorphic b x u = v := (realToHolomorphic b x).apply_symm_apply v
  rw [← hv, metricCotangentHomeomorph_apply_real]

omit [T2Space X] [CompactSpace X] in
theorem metricCotangentHomeomorph_control :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    (metricCotangentHomeomorph b g) ⁻¹' K = {z : TotalSpace Unit HT | z.snd = 0} := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  ext ⟨x, v⟩
  let u := (realToHolomorphic b x).symm v
  have hv : realToHolomorphic b x u = v := (realToHolomorphic b x).apply_symm_apply v
  change metricCotangentHomeomorph b g ⟨x, v⟩ ∈ K ↔ v = 0
  rw [← hv, metricCotangentHomeomorph_apply_real]
  change (interleavedMetric b g).inner x u = 0 ↔ realToHolomorphic b x u = 0
  constructor
  · intro hu
    have hz : u = 0 := by
      by_contra hne
      have hp := (interleavedMetric b g).pos x u hne
      simp [hu] at hp
    simp [hz]
  · intro hu
    have hz : u = 0 := (realToHolomorphic b x).map_eq_zero_iff.mp hu
    simp [hz]

end IndexInterop
