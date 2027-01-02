module

public import ComplexGeometryHRR.MetricKZeroInverse
public import ComplexGeometryHRR.TangentThomFormula
public import AtiyahSinger.Topology.ChernCharacterKZero
public import AtiyahSinger.Topology.CompactManifoldPairing
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates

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
  t2Space_totalSpace locallyCompactSpace_totalSpace sumTopology isFiniteRank_restrict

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

local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- The actual section operator has the characteristic number of the
coefficient bundle and the holomorphic tangent bundle. -/
theorem dolbeault_characteristic_number :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    letI := modelTopology (H r) V
    letI := coefficient_finite P
    letI := modelTopology (EuclideanSpace ℂ (Fin ke)) Ev
    letI := modelTopology (EuclideanSpace ℂ (Fin ko)) Od
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ke)) Ev
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ko)) Od
    letI := complexificationTopology W RT
    ∀ (_H : ContinuousHermitianMetric (fun x ↦ ℂ ⊗[ℝ] RT x)),
      ((differential b P g h 0 ee eo).toLinearMap.index : ℚ) =
        compactManifoldCohomologyIntegral (interleavedOrientation b)
          (ordinaryDegree (Nat.mul_comm n 2).symm
            (cupSeries (fun j ↦ chernCharacterKZeroComponent X j (AtiyahSinger.ComplexBundle.kZeroClass V))
              (toddClassComponent HT (tangentHermitian b g)) n)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let := modelTopology (H r) V
  let := coefficient_finite P
  let := modelTopology (EuclideanSpace ℂ (Fin ke)) Ev
  let := modelTopology (EuclideanSpace ℂ (Fin ko)) Od
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ke)) Ev
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ko)) Od
  let := complexificationTopology W RT
  intro H
  let G := interleavedMetric b g
  have hb := dolbeault_base_number b P g h ee eo (interleavedOrientation b) G H
  have hk := dolbeault_class_tangent_thom b P g h ee eo
  have hi := supported_homeomorph_equiv_symm G.flatHomeomorph (dolbeault_class b P g h ee eo)
  change (tangentCotangentKZeroEquiv G).symm (dolbeault_class b P g h ee eo) = _ at hi
  rw [hi, hk] at hb
  have ht := signed_base_tangent_thom b G (tangentHermitian b g) H
    (AtiyahSinger.ComplexBundle.kZeroClass V)
  have hc := congrArg (compactManifoldCohomologyIntegral (interleavedOrientation b)) ht
  rw [map_smul] at hc
  exact hb.trans (by simpa only [smul_eq_mul] using hc)

end IndexInterop
