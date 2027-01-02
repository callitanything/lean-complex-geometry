module

public import ComplexGeometryHRR.RealToHolomorphic
public import ComplexGeometryHRR.SplitBundle
public import AtiyahSinger.Topology.ModelBundleTopology
import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! The holomorphic tangent bundle and the interleaved real atlas. -/

noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry
open scoped Manifold ContDiff TensorProduct

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Model norms serve only for retyping the total space. They do not
give a continuous Hermitian metric on the bundle. -/
abbrev holTangentNorm [ChartedSpace (H n) X] (x : X) :
    NormedAddCommGroup (TangentSpace 𝓘(ℂ, H n) x) :=
  inferInstanceAs (NormedAddCommGroup (H n))

attribute [local instance] holTangentNorm

abbrev holTangentNormedSpace [ChartedSpace (H n) X] (x : X) :
    NormedSpace ℂ (TangentSpace 𝓘(ℂ, H n) x) :=
  inferInstanceAs (NormedSpace ℂ (H n))

attribute [local instance] holTangentNormedSpace sumTopology isFiniteRank_sum

variable {A : Atlas X} (b : A.Pure n)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

theorem holTangent_rank :
    letI := b.charted
    ∀ x : X, Module.finrank ℂ (HT x) = n := by
  let := b.charted
  intro x
  rw [(tangentSpaceCastModel 𝓘(ℂ, H n) x).toLinearEquiv.finrank_eq]
  simp [H]

/-- The actual complexification used by the real index formula. -/
def holTangent_split :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    letI := complexificationTopology W RT
    Iso (fun x ↦ ℂ ⊗[ℝ] RT x) (HT ×ᵇ (fun x ↦ Bar (HT x))) := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  letI : ∀ x, Module ℝ (HT x) := fun _ ↦ inferInstanceAs (Module ℝ (H n))
  letI : ∀ x, IsScalarTower ℝ ℂ (HT x) :=
    fun _ ↦ inferInstanceAs (IsScalarTower ℝ ℂ (H n))
  let f : ∀ x, RT x ≃ₗ[ℝ] HT x := fun x ↦ realToHolomorphic b x
  exact split_bundle W RT HT f ((continuous_unitTotalEquiv_symm (H n) HT).comp
    (continuous_realToHolomorphic b))

end IndexInterop
