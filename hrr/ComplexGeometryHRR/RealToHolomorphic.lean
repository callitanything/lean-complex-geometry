module

public import ComplexGeometryHRR.AntiOverlap
public import ANNS.ChapterIII.VelocityCharts
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas

@[expose] public section

/-! The real coordinates are interleaved. Compare the tangent
trivializations before comparing the two total-space topologies. -/

noncomputable section
namespace IndexInterop

open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Bundle Set
open scoped Manifold ContDiff Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Atlas X} (b : A.Pure n)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

theorem real_velocity_interleaved (p i x : X) (hp : x ∈ (b.coord p).source) (hi : x ∈ (b.coord i).source) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b 1
    ∀ u : W, toComplex n (tangentCoordChange 𝓘(ℝ, W) p i x u) =
      b.velocity p i x (toComplex n u) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b 1
  intro u
  let f := toComplex n
  let φ := DolbeaultRealAtlas.coord b p
  have t : f (φ x) = b.coord p x := f.apply_symm_apply (b.coord p x)
  have hd : HasFDerivAt (b.coord i ∘ (b.coord p).symm)
      ((complexTransition b p i x).restrictScalars ℝ) (f (φ x)) := by
    rw [t]
    exact transition_derivative b p i x hp hi
  have hdcomp := f.symm.hasFDerivAt.comp (φ x) (hd.comp (φ x) f.hasFDerivAt)
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change f (fderiv ℝ (f.symm ∘ (b.coord i ∘ (b.coord p).symm) ∘ f) (φ x) u) =
    (complexTransition b p i x) (f u)
  rw [hdcomp.fderiv]
  exact f.apply_symm_apply _

/-- Convert the real tangent fiber to holomorphic coordinates. The map
depends on the chosen model of the same pure atlas. -/
def realToHolomorphic (x : X) :
    letI := DolbeaultRealAtlas.charted b
    TangentSpace 𝓘(ℝ, W) x ≃ₗ[ℝ] H n := by
  letI := DolbeaultRealAtlas.charted b
  exact ((tangentSpaceCastModel 𝓘(ℝ, W) x).trans (toComplex n)).toLinearEquiv

theorem real_to_holomorphic_coordinates (x i : X) (hi : x ∈ (b.coord i).source) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b 1
    letI := b.charted
    letI := b.complex 1
    ∀ v : TangentSpace 𝓘(ℝ, W) x,
      toComplex n ((trivializationAt W (TangentSpace 𝓘(ℝ, W)) i) ⟨x, v⟩).2 =
        ((trivializationAt (H n) (TangentSpace 𝓘(ℂ, H n)) i)
          ⟨x, (realToHolomorphic b x v : H n)⟩).2 := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b 1
  let := b.charted
  let := b.complex 1
  intro v
  change toComplex n (tangentCoordChange 𝓘(ℝ, W) x i x (tangentSpaceCastModel 𝓘(ℝ, W) x v)) =
    tangentCoordChange 𝓘(ℂ, H n) x i x (realToHolomorphic b x v)
  rw [b.holomorphic_velocity]
  exact real_velocity_interleaved b x i x (b.mem x) hi _

theorem continuous_realToHolomorphic :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b 1
    letI := b.charted
    letI := b.complex 1
    Continuous (fun z : TangentBundle 𝓘(ℝ, W) X ↦
      (⟨z.proj, realToHolomorphic b z.proj z.snd⟩ : TangentBundle 𝓘(ℂ, H n) X)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b 1
  let := b.charted
  let := b.complex 1
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz := (FiberBundle.continuousAt_totalSpace W (fun t : TangentBundle 𝓘(ℝ, W) X ↦ t)
    (x₀ := z)).mp continuousAt_id
  refine (FiberBundle.continuousAt_totalSpace (H n) _).mpr ⟨hz.1, ?_⟩
  apply ((toComplex n).continuous.continuousAt.comp hz.2).congr_of_eventuallyEq
  filter_upwards [hz.1.preimage_mem_nhds ((b.coord z.proj).open_source.mem_nhds (b.mem z.proj))]
    with w hw
  exact (real_to_holomorphic_coordinates b w.proj z.proj hw w.snd).symm

end IndexInterop
