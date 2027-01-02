module

public import ComplexGeometry.Surface.Period.Potential.LocalSplitting
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import ComplexGeometry.Manifold.OneForm.Integral.SmoothPeriodCorrection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Local primitives of real one-forms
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
variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] (hU : iSup U = ⊤) (z : A (holomorphicAdditiveSheaf E M) U 1)

include hU in
theorem local_primitives (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0)
    (q : ℂ →L[ℝ] ℝ) :
    ∃ u : ι → M → ℝ, (∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (u i) x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → u j x - u i x = q (value z i j x) := by
  let := isManifold_real E M
  have hc (x : M) : ∃ i, x ∈ U i := Opens.mem_iSup.mp (by rw [hU]; trivial)
  choose a ha using hc
  let v (i : ι) (x : M) : ℝ := q (value z (a x) i x)
  have he (i j : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      v j x - v i x = q (value z i j x) := by
    unfold v
    rw [← add_value z hz (ha x) hi hj,map_add,add_sub_cancel_left]
  have hd (i j : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (v i - v j) x := by
    have h := q.contMDiff.contMDiffAt.comp x
      (contMDiffAt_real (holomorphic_value z hj hi))
    apply h.congr_of_eventuallyEq
    filter_upwards [(U i).isOpen.eventually_mem hi, (U j).isOpen.eventually_mem hj]
      with y hyi hyj
    exact he j i y hyj hyi
  obtain ⟨b,hb⟩ := exists_smooth_correction (s := fun i ↦ (U i : Set M))
    (fun i ↦ (U i).isOpen) (fun x ↦ ⟨a x,ha x⟩) v hd
  refine ⟨fun i ↦ v i - b,hb,?_⟩
  intro i j x hi hj
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right, he i j x hi hj]

end Potentials
end ComplexGeometry.SurfaceAnalysis
