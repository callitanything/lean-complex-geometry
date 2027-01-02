module

public import ComplexGeometryHRR.MetricCotangentTwistedRead
import AtiyahSinger.Algebra.ExteriorTopology
import AtiyahSinger.Geometry.CotangentSupport
import AtiyahSinger.Topology.BundleTensor
import AtiyahSinger.Topology.ExteriorBundle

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
/-- The cotangent comparison evaluated on an arbitrary holomorphic tangent vector. -/
theorem metricCotangentHomeomorph_apply (x : X) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    ∀ w : HT x, metricCotangentHomeomorph b g ⟨x, w⟩ =
      ⟨x, (interleavedMetric b g).inner x ((realToHolomorphic b x).symm w)⟩ := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  intro w
  have h := metricCotangentHomeomorph_apply_real b g x ((realToHolomorphic b x).symm w)
  have hv : (⟨x, realToHolomorphic b x ((realToHolomorphic b x).symm w)⟩ : Z) = ⟨x, w⟩ :=
    congrArg (TotalSpace.mk' Unit x) ((realToHolomorphic b x).apply_symm_apply w)
  exact (congrArg (metricCotangentHomeomorph b g) hv).symm.trans h

end IndexInterop
