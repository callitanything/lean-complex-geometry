module

public import ComplexGeometryHRR.TangentSplit
public import ComplexGeometryHRR.FlagReverse
public import ComplexGeometryHRR.ThomProduct
public import AtiyahSinger.Geometry.TangentCharacteristicClasses

@[expose] public section

/-! The conjugate Todd series occurs in the actual square of the
A-hat class of the real tangent bundle. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry
open scoped Manifold ContDiff TensorProduct

attribute [local instance] holTangentNorm holTangentNormedSpace sumTopology isFiniteRank_sum

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n : ℕ} {A : Atlas X} (b : A.Pure n)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

/-- All dimensions, all choices of the two continuous Hermitian metrics. -/
theorem tangent_todd :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    letI := complexificationTopology W RT
    ∀ (h : ContinuousHermitianMetric HT)
      (g : ContinuousHermitianMetric (fun x ↦ ℂ ⊗[ℝ] RT x)),
    tangentAHatSquareComponent (n := n * 2) (M := X) g =
      cupSeries (toddClassComponent HT h) (fun j ↦ (-1 : ℚ) ^ j • toddClassComponent HT h j) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let := complexificationTopology W RT
  let := isFiniteRank_complexification W RT
  intro h g
  have ht : tangentAHatSquareComponent (n := n * 2) (M := X) g =
      toddClassComponent (fun x ↦ ℂ ⊗[ℝ] RT x) g :=
    funext (tangentAHatSquareComponent_eq_todd (n := n * 2) (M := X) g)
  rw [ht]
  apply series_ext
  have hneg := series_sign (toddClassComponent HT h) 0
  simp only [Nat.zero_add, pow_zero, map_one, one_mul] at hneg
  rw [series_cup, hneg]
  exact Bar.todd_iso_sum HT h g n (holTangent_rank b) (holTangent_split b)

/-- After the supported Thom calculation the base factor is the Todd
class of the holomorphic tangent, with both signs accounted for. -/
theorem tangent_thom_product :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := isFiniteRank_model (H n) HT
    letI := complexificationTopology W RT
    ∀ (h : ContinuousHermitianMetric HT)
      (g : ContinuousHermitianMetric (fun x ↦ ℂ ⊗[ℝ] RT x))
      (u : ComplexKZero X),
    (fun k ↦ (-1 : ℚ) ^ (n * 2 * (n * 2 + 1) / 2) •
      cupSeries (thomImageComponent h n (holTangent_rank b) u)
        (tangentAHatSquareComponent (n := n * 2) (M := X) g) k) =
    cupSeries (fun j ↦ chernCharacterKZeroComponent X j u) (toddClassComponent HT h) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let := complexificationTopology W RT
  intro h g u
  have hs : n * 2 * (n * 2 + 1) / 2 = 2 * n * (2 * n + 1) / 2 := by
    rw [Nat.mul_comm n 2]
  simp_rw [tangent_todd b h g, hs]
  exact thom_product_components h n (holTangent_rank b) u

end IndexInterop
