module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Reading a local biholomorphism in shifted target coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {f : X → Y} {x : X}

theorem hasFDerivAt_chart_of_bijective (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd : Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) (e : F ≃L[ℂ] ℂ × ℂ) :
    ∃ A : E →L[ℂ] ℂ × ℂ, HasFDerivAt
        (fun z ↦ e (chartAt F (f x) (f ((chartAt E x).symm z))) - e (chartAt F (f x) (f x)))
        A (chartAt E x x) ∧ Bijective A := by
  let P := chartAt F (f x) ∘ f ∘ (chartAt E x).symm
  have hc := (chartAt E x).map_source (mem_chart_source E x)
  have hy : f ((chartAt E x).symm (chartAt E x x)) ∈ (chartAt F (f x)).source := by
    rw [(chartAt E x).left_inv (mem_chart_source E x)]
    exact mem_chart_source F (f x)
  have hinv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x).symm (chartAt E x x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hc
  have hfx : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f ((chartAt E x).symm (chartAt E x x)) := by
    rwa [(chartAt E x).left_inv (mem_chart_source E x)]
  have hp : ContDiffAt ℂ ∞ P (chartAt E x x) :=
    ((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f x)) hy).comp (chartAt E x x)
      (hfx.comp (chartAt E x x) hinv)).contDiffAt
  rw [(hf.mdifferentiableAt (by simp)).mfderiv_abuse] at hd
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at hd
  change Bijective (fderiv ℂ P (chartAt E x x)) at hd
  refine ⟨e.toContinuousLinearMap.comp (fderiv ℂ P (chartAt E x x)),?_,e.bijective.comp hd⟩
  exact (e.hasFDerivAt.comp _ (hp.differentiableAt (by simp)).hasFDerivAt).sub_const _

end ComplexGeometry
