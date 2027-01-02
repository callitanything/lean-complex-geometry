module

public import ComplexGeometryHRR.TangentSplit
import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! On total spaces, both directions of the map between the real and
holomorphic tangent are continuous in the actual bundle topologies. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold Topology

attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Atlas X} (b : A.Pure n)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "TM" => TangentBundle 𝓘(ℝ, W) X
local notation "HM" => TangentBundle 𝓘(ℂ, H n) X
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

theorem continuous_holomorphicToReal :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b 1
    letI := b.charted
    letI := b.complex 1
    Continuous (fun z : HM ↦
      (⟨z.proj, (realToHolomorphic b z.proj).symm z.snd⟩ : TM)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b 1
  let := b.charted
  let := b.complex 1
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz := (FiberBundle.continuousAt_totalSpace (H n) (fun t : HM ↦ t)
    (x₀ := z)).mp continuousAt_id
  refine (FiberBundle.continuousAt_totalSpace W _).mpr ⟨hz.1, ?_⟩
  apply ((toComplex n).symm.continuous.continuousAt.comp hz.2).congr_of_eventuallyEq
  filter_upwards [hz.1.preimage_mem_nhds ((b.coord z.proj).open_source.mem_nhds (b.mem z.proj))]
    with w hw
  have hc := real_to_holomorphic_coordinates b w.proj z.proj hw
    ((realToHolomorphic b w.proj).symm w.snd)
  have hv : realToHolomorphic b w.proj ((realToHolomorphic b w.proj).symm w.snd) = w.snd :=
    (realToHolomorphic b w.proj).apply_symm_apply w.snd
  rw [hv] at hc
  exact (toComplex n).eq_symm_apply.mpr hc

/-- A change of presentation of the same real tangent vectors. -/
def realHolomorphicTotal :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    TM ≃ₜ TotalSpace Unit HT := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  let f : TM ≃ₜ HM :=
    { toFun := fun z ↦ ⟨z.proj, realToHolomorphic b z.proj z.snd⟩
      invFun := fun z ↦ ⟨z.proj, (realToHolomorphic b z.proj).symm z.snd⟩
      left_inv := by
        rintro ⟨x, v⟩
        exact congrArg (TotalSpace.mk' W x) ((realToHolomorphic b x).symm_apply_apply v)
      right_inv := by
        rintro ⟨x, v⟩
        exact congrArg (TotalSpace.mk' (H n) x) ((realToHolomorphic b x).apply_symm_apply v)
      continuous_toFun := continuous_realToHolomorphic b
      continuous_invFun := continuous_holomorphicToReal b }
  exact f.trans (unitTotalHomeomorph (H n) HT).symm

theorem realHolomorphicTotal_apply :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    ∀ z : TM, realHolomorphicTotal b z =
      ⟨z.proj, realToHolomorphic b z.proj z.snd⟩ := by
  intros
  rfl

end IndexInterop
