module

public import ComplexGeometryHRR.TangentPullback
public import ComplexGeometryHRR.TangentIntegral
public import ComplexGeometryHRR.ThomProduct
public import ComplexGeometryHRR.EvenReindex
public import AtiyahSinger.Geometry.TangentCharacteristicClasses
public import AtiyahSinger.Geometry.TangentFiberIntegration

@[expose] public section

/-! Compute every component of the supported character after pushing down
along the tangent bundle of a pure complex atlas. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Bundle ContDiff Manifold TensorProduct

attribute [local instance] holTangentNorm holTangentNormedSpace
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n : ℕ} {A : Atlas X} (b : A.Pure n)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "TM" => TangentBundle 𝓘(ℝ, W) X
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

private theorem degree_pullback {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {i j k : ℕ} (a : i = j) (c : j = k) (u : compactSupportCohomology ℚ Z i) :
    supportedDegree (a.trans c) (compactSupportCohomologyHomeomorphPullback ℚ e i u) =
      compactSupportCohomologyHomeomorphPullback ℚ e k (supportedDegree c (supportedDegree a u)) := by
  subst j k
  rfl

/-- The class on the original real tangent space, using the inverse
of the real-to-holomorphic homeomorphism to transport the complex Thom image. -/
def tangentThom :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    ContinuousHermitianMetric HT → ComplexKZero X → CompactSupportKZero TM := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  intro h u
  exact compactSupportKZeroHomeomorph (realHolomorphicTotal b).symm
    (h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm u))

theorem integrated_tangent_thom :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    ∀ (G : SmoothTangentMetric (n := n * 2) (M := X)) (h : ContinuousHermitianMetric HT)
      (u : ComplexKZero X),
      integratedWeight n (H := compactSupportCohomology ℚ TM)
        (tangentCohomologyFiberIntegral G (interleavedOrientation b))
        (fun k ↦ G.tangentCompactSupportChernCharacterComponent k (tangentThom b h u))
        (Nat.mul_comm n 2) = thomImageComponent h n (holTangent_rank b) u := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  intro G h u
  funext j
  let q := h.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm u)
  let a := h.compactSupportChernCharacterComponent n (holTangent_rank b) (n + j) q
  have d : 2 * (n + j) = 2 * j + 2 * n := by omega
  have c : 2 * j + 2 * n = 2 * j + n * 2 := congrArg (2 * j + ·) (Nat.mul_comm n 2).symm
  change tangentCohomologyFiberIntegral G (interleavedOrientation b) (2 * j)
    (supportedDegree (d.trans c) (G.tangentCompactSupportChernCharacterComponent (n + j)
      (compactSupportKZeroHomeomorph (realHolomorphicTotal b).symm q))) = _
  rw [tangent_character_pullback G h n (holTangent_rank b), degree_pullback]
  exact tangent_complex_integral b G h (2 * j) (supportedDegree d a)

end IndexInterop
