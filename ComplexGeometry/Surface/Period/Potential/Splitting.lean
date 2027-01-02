module

public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import ComplexGeometry.Surface.Period.Potential.LocalSplitting
import ComplexGeometry.Surface.Period.Potential.LocalPrimitives

/-!
# A global defect from local smooth functions
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Function Set
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology ContDiff Manifold
open ComplexGeometry

namespace ComplexGeometry.SurfaceAnalysis
namespace Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} {U : ι → Opens M}

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
structure Split (z : A (holomorphicAdditiveSheaf E M) U 1) where
  f : ι → M → ℂ
  smooth : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (f i) x
  sub : ∀ i j x, x ∈ U i → x ∈ U j → f j x - f i x = value z i j x

theorem exists_split [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] (hU : iSup U = ⊤) {z : A (holomorphicAdditiveSheaf E M) U 1}
    (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0) : Nonempty (Split z) := by
  obtain ⟨a,ha,hra⟩ := local_primitives hU z hz Complex.reCLM
  obtain ⟨b,hb,hib⟩ := local_primitives hU z hz Complex.imCLM
  refine ⟨⟨fun i y ↦ Complex.equivRealProdCLM.symm (a i y,b i y),?_,?_⟩⟩
  · intro i x h
    exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      ((ha i x h).prodMk_space (hb i x h))
  · intro i j x hi hj
    apply Complex.ext
    · exact hra i j x hi hj
    · exact hib i j x hi hj

theorem defect_sub {f g : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g x) :
    defect E (f - g) x = defect E f x - defect E g x := by
  funext v
  let a : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) f x
  let b : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x
  simp only [defect, mfderiv_sub (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    Pi.sub_apply]
  change (a (Complex.I • v) - b (Complex.I • v)).im - (a v - b v).re =
    ((a (Complex.I • v)).im - (a v).re) - ((b (Complex.I • v)).im - (b v).re)
  simp only [Complex.sub_im,Complex.sub_re]
  ring

variable {z : A (holomorphicAdditiveSheaf E M) U 1}

theorem Split.agree (s : Split z) {i j : ι} {x : M} (hi : x ∈ U i) (hj : x ∈ U j) :
    defect E (s.f i) x = defect E (s.f j) x := by
  have he : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (s.f i - s.f j) x := by
    apply (holomorphic_value z hj hi).congr_of_eventuallyEq
    filter_upwards [(U i).isOpen.eventually_mem hi,(U j).isOpen.eventually_mem hj] with y a b
    exact s.sub j i y b a
  have ht := defect_zero he
  rwa [defect_sub (s.smooth i x hi) (s.smooth j x hj),sub_eq_zero] at ht

theorem Split.exists_defect (s : Split z) (hU : iSup U = ⊤) :
    ∃ t : M → E → ℝ, ∀ i x, x ∈ U i → t x = defect E (s.f i) x := by
  have hc (x : M) : ∃ i, x ∈ U i := Opens.mem_iSup.mp (by rw [hU]; trivial)
  choose a ha using hc
  exact ⟨fun x ↦ defect E (s.f (a x)) x, fun i x hi ↦ s.agree (ha x) hi⟩

end Potentials
end ComplexGeometry.SurfaceAnalysis
