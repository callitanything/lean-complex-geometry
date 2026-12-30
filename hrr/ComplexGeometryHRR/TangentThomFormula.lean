module

public import ComplexGeometryHRR.IntegratedThom
public import ComplexGeometryHRR.TangentTodd
public import AtiyahSinger.Analysis.BaseCohomologicalIndexTheorem

@[expose] public section

/-! The base characteristic class and the topological index of the
holomorphic tangent Thom image, with any K-theory coefficient. -/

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

omit [T2Space X] [CompactSpace X] in
private theorem degree_back {i j : ℕ} (e : i = j)
    (v : singularCohomology ℚ X i) (w : singularCohomology ℚ X j)
    (h : ordinaryDegree e v = w) : v = ordinaryDegree e.symm w := by
  subst j
  exact h

theorem signed_base_tangent_thom :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    letI := complexificationTopology W RT
    ∀ (G : SmoothTangentMetric (n := n * 2) (M := X)) (h : ContinuousHermitianMetric HT)
      (g : ContinuousHermitianMetric (fun x ↦ ℂ ⊗[ℝ] RT x)) (u : ComplexKZero X),
      (-1 : ℚ) ^ (n * 2 * (n * 2 + 1) / 2) •
        baseIndexCharacteristicClass (interleavedOrientation b) G g (tangentThom b h u) =
      ordinaryDegree (Nat.mul_comm n 2).symm
        (cupSeries (fun j ↦ chernCharacterKZeroComponent X j u) (toddClassComponent HT h) n) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let := complexificationTopology W RT
  intro G h g u
  apply degree_back (Nat.mul_comm n 2)
  rw [map_smul]
  have ht := top_degree_convolution n (H := compactSupportCohomology ℚ TM)
    (tangentCohomologyFiberIntegral G (interleavedOrientation b))
    (fun k ↦ G.tangentCompactSupportChernCharacterComponent k (tangentThom b h u))
    (tangentAHatSquareComponent (n := n * 2) (M := X) g) (Nat.mul_comm n 2)
  unfold baseIndexCharacteristicClass
  rw [ht, integrated_tangent_thom b G h u]
  exact congrFun (tangent_thom_product b h g u) n

/-- The characteristic number with the interleaved orientation of the atlas.
Identification of the Dolbeault symbol with this K class is a separate problem. -/
theorem topological_index_tangent_thom :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    letI := complexificationTopology W RT
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    ∀ (h : ContinuousHermitianMetric HT) (u : ComplexKZero X),
    ((topologicalIndex W X (tangentThom b h u) : ℤ) : ℚ) =
      compactManifoldCohomologyIntegral (interleavedOrientation b)
        (ordinaryDegree (Nat.mul_comm n 2).symm
          (cupSeries (fun j ↦ chernCharacterKZeroComponent X j u) (toddClassComponent HT h) n)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let := complexificationTopology W RT
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let G : SmoothTangentMetric (n := n * 2) (M := X) :=
    Classical.choice SmoothTangentMetric.nonempty
  let := isFiniteRank_complexification W RT
  let g := (nonempty_continuousHermitianMetric (fun x ↦ ℂ ⊗[ℝ] RT x)).some
  intro h u
  rw [topologicalIndex_eq_base_characteristic_number (interleavedOrientation b) G g,
    ← signed_base_tangent_thom b G h g u, map_smul, smul_eq_mul]

end IndexInterop
