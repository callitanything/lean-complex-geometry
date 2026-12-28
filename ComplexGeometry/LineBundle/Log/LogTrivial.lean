module

public import ComplexGeometry.LineBundle.Log.LogPrimitive
public import ComplexGeometry.LineBundle.Log.LogPullback
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Triviality from a vanishing additive logarithm class
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (u : L.LogAtlas)

theorem isTrivial_of_holomorphicClass_eq_zero
    (h : u.holomorphicClass = 0) : L.IsTrivial := by
  obtain ⟨g, hg, hadd⟩ := u.exists_primitive h
  let s : M → ℂ := fun x ↦ (Exp (-g x x)).val
  have hs : s ∈ L.sections := by
    apply L.mem_sections_iff_at_index.mpr
    intro x
    have hreg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun y ↦ (Exp (-g x y)).val) x := by
      change ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y ↦ Complex.exp ((-g x y) * period)) x
      exact Complex.contDiff_exp.contMDiff.contMDiffAt.comp x
        (((hg x x (u.mem x)).contMDiffAt ((u.U x).isOpen.mem_nhds (u.mem x))).neg.mul contMDiffAt_const)
    apply hreg.congr_of_eventuallyEq
    filter_upwards [(u.U x).isOpen.mem_nhds (u.mem x)] with y hy
    change L.factor (L.indexAt y) (L.indexAt x) y * (Exp (-g y y)).val = _
    rw [← u.exp x y y hy (u.mem y)]
    change Complex.exp (u.log x y y * period) * Complex.exp (-g y y * period) =
      Complex.exp (-g x y * period)
    rw [← Complex.exp_add, ← hadd x y y hy (u.mem y)]
    congr 1
    ring
  refine ⟨⟨s, hs⟩, ?_⟩
  intro x
  exact Units.ne_zero _

variable {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {f : N → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

theorem isTrivial_pullback_of_zero
    (h : holomorphicCohomologyPullback hf 1 u.holomorphicClass = 0) :
    (L.pullback hf).IsTrivial := by
  apply (u.pullback hf).isTrivial_of_holomorphicClass_eq_zero
  rw [(u.pullback_holomorphicClass hf), h]

end LineCocycle.LogAtlas

end ComplexGeometry
