module

public import ComplexGeometryHRR.AntiPart
public import ComplexGeometryHRR.DolbeaultSymbolEvaluation
import ComplexGeometry.Analysis.Dolbeault.ChartSmooth
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas

@[expose] public section

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry
open scoped ContDiff Manifold Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Atlas X} (b : A.Pure n)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

theorem chart_inverse_smooth (i x : X) (hx : x ∈ (b.coord i).source) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffAt 𝓘(ℝ, H n) 𝓘(ℝ, W) ∞ (b.coord i).symm (b.coord i x) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  have hm := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, W)) (n := ∞) (chart_mem_atlas W x)
  have hc := contMDiffAt_of_mem_maximalAtlas hm (mem_chart_source W x)
  rw [contMDiffAt_iff_target]
  refine ⟨(b.coord i).symm.continuousAt ((b.coord i).map_source hx), ?_⟩
  rw [(b.coord i).left_inv hx, contMDiffAt_iff_contDiffAt]
  exact (DolbeaultRealAtlas.contMDiffAt_iff_chart b (b.admitted i) hx).mp hc

def cotangentInChart (i x : X) :
    letI := DolbeaultRealAtlas.charted b
    (TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ) →ₗ[ℝ] (H n →L[ℝ] ℝ) := by
  letI := DolbeaultRealAtlas.charted b
  let L := mfderiv 𝓘(ℝ, H n) 𝓘(ℝ, W) (b.coord i).symm (b.coord i x)
  exact { toFun := fun ξ ↦ ξ.comp L
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }

theorem chart_covector_jet (i x : X) (hx : x ∈ (b.coord i).source) :
    letI := DolbeaultRealAtlas.charted b
    ∀ (φ : X → ℝ), ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℝ) ∞ φ →
      fderiv ℝ (φ ∘ (b.coord i).symm) (b.coord i x) =
        cotangentInChart b i x (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, ℝ) φ x) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro φ hφ
  have hc := mfderiv_comp (I := 𝓘(ℝ, H n)) (I' := 𝓘(ℝ, W)) (I'' := 𝓘(ℝ, ℝ))
    (b.coord i x) (hφ.contMDiffAt.mdifferentiableAt (by simp))
    ((chart_inverse_smooth b i x hx).mdifferentiableAt (by simp))
  erw [(b.coord i).left_inv hx] at hc
  rw [mfderiv_eq_fderiv] at hc
  exact hc

/-- The actual chart transition is complex linear to first order. -/
def complexTransition (i j x : X) : H n →L[ℂ] H n :=
  fderiv ℂ ((b.coord j) ∘ (b.coord i).symm) (b.coord i x)

theorem transition_derivative (i j x : X)
    (hi : x ∈ (b.coord i).source) (hj : x ∈ (b.coord j).source) :
    HasFDerivAt ((b.coord j) ∘ (b.coord i).symm)
      ((complexTransition b i j x).restrictScalars ℝ) (b.coord i x) := by
  have hmem : b.coord i x ∈ ((b.coord i).symm.trans (b.coord j)).source :=
    ⟨(b.coord i).map_source hi, by simpa [(b.coord i).left_inv hi] using hj⟩
  have ha := (Atlas.Pure.transition (b.admitted i) (b.admitted j)).forward _ hmem
  exact ha.differentiableAt.hasFDerivAt.restrictScalars ℝ

theorem cotangent_change [T2Space X] [CompactSpace X] (i j x : X)
    (hi : x ∈ (b.coord i).source) (hj : x ∈ (b.coord j).source) :
    letI := DolbeaultRealAtlas.charted b
    ∀ ξ : TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ,
      cotangentInChart b i x ξ = (cotangentInChart b j x ξ).comp
        ((complexTransition b i j x).restrictScalars ℝ) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  intro ξ
  obtain ⟨φ, hφ, _, hξ⟩ := exists_scalar_jet x ξ
  subst ξ
  rw [← chart_covector_jet b i x hi φ hφ, ← chart_covector_jet b j x hj φ hφ]
  have hg := ((DolbeaultRealAtlas.contMDiffAt_iff_chart b (b.admitted j) hj).mp
    hφ.contMDiffAt).differentiableAt (by simp)
  have hd := transition_derivative b i j x hi hj
  have he : (b.coord j ∘ (b.coord i).symm) (b.coord i x) = b.coord j x := by
    simp [(b.coord i).left_inv hi]
  have hp : HasFDerivAt (φ ∘ (b.coord j).symm)
      (fderiv ℝ (φ ∘ (b.coord j).symm) (b.coord j x))
      ((b.coord j ∘ (b.coord i).symm) (b.coord i x)) := he.symm ▸ hg.hasFDerivAt
  apply HasFDerivAt.fderiv
  apply (hp.comp (b.coord i x) hd).congr_of_eventuallyEq
  have hpre := (b.coord i).symm.continuousAt ((b.coord i).map_source hi)
  have h0 : (b.coord i).symm (b.coord i x) ∈ (b.coord j).source := by
    rwa [(b.coord i).left_inv hi]
  filter_upwards [hpre.preimage_mem_nhds ((b.coord j).open_source.mem_nhds h0)] with y hy
  simp only [Function.comp_apply, (b.coord j).left_inv hy]

theorem antiholomorphicPart_overlap [T2Space X] [CompactSpace X] (i j x : X)
    (hi : x ∈ (b.coord i).source) (hj : x ∈ (b.coord j).source) :
    letI := DolbeaultRealAtlas.charted b
    ∀ (ξ : TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ) (v : H n),
      antiholomorphicPart (cotangentInChart b i x ξ) v =
        antiholomorphicPart (cotangentInChart b j x ξ) (complexTransition b i j x v) := by
  let := DolbeaultRealAtlas.charted b
  intro ξ v
  rw [cotangent_change b i j x hi hj ξ, antiholomorphicPart_pull]


end IndexInterop
