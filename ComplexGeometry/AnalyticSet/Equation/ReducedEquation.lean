module

import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedSupport
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
public import Mathlib.Analysis.InnerProductSpace.Basic
public import SeveralComplexVariables.AnalyticGerm
import ComplexGeometry.Manifold.Chart.ChartFunctions
import SeveralComplexVariables.AnalyticGerm.Fiber

/-!
# Local generators of the ideal of an analytic hypersurface

The universal property uses functions on the manifold. A squarefree
equation in any local chart satisfies it.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A local generator for the ideal of germs vanishing on a hypersurface. -/
structure IsReducedEquationAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) (f : M → ℂ) (x : M) : Prop where
  regular : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x
  nonzero : ∃ᶠ y in 𝓝 x, f y ≠ 0
  support : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ f y = 0
  divides : ∀ g : M → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x →
    (∀ᶠ y in 𝓝 x, y ∈ Z → g y = 0) →
    ∃ h : M → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ h x ∧ g =ᶠ[𝓝 x] f * h

variable {x c : M} {Z : Set M} {f g : M → ℂ}

theorem IsReducedEquationAt.associated (hf : IsReducedEquationAt E Z f x)
    (hg : IsReducedEquationAt E Z g x) : LocallyAssociatedAt E f g x := by
  have hgf : ∀ᶠ y in 𝓝 x, y ∈ Z → g y = 0 := by
    filter_upwards [hg.support] with y hy hZ
    exact hy.mp hZ
  have hfg : ∀ᶠ y in 𝓝 x, y ∈ Z → f y = 0 := by
    filter_upwards [hf.support] with y hy hZ
    exact hy.mp hZ
  obtain ⟨u, hu, heu⟩ := hf.divides g hg.regular hgf
  obtain ⟨v, hv, hev⟩ := hg.divides f hf.regular hfg
  have he : ∀ᶠ y in 𝓝 x, f y = (v y * u y) * f y := by
    filter_upwards [heu, hev] with y hyu hyv
    change g y = f y * u y at hyu
    change f y = g y * v y at hyv
    calc
      f y = g y * v y := hyv
      _ = (f y * u y) * v y := by rw [hyu]
      _ = (v y * u y) * f y := by ring
  have hval := LocallyAssociatedAt.unique_value hf.nonzero continuousAt_const
    (hv.mul hu).continuousAt (Filter.Eventually.of_forall (fun y ↦ (one_mul (f y)).symm)) he
  have hune : u x ≠ 0 := by
    intro hz
    have : v x * u x = 1 := by simpa using hval.symm
    rw [hz, mul_zero] at this
    exact zero_ne_one this
  refine ⟨u, hu, hune, ?_⟩
  filter_upwards [heu] with y hy
  simpa only [Pi.mul_apply, mul_comm] using hy

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem IsReducedEquationAt.of_squarefree_chart (hc : x ∈ (chartAt E c).source)
    (hf : AnalyticAt ℂ (f ∘ (chartAt E c).symm) (chartAt E c x))
    (hr : Squarefree (ofAnalyticAt _ hf))
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ f y = 0) :
    IsReducedEquationAt E Z f x := by
  let e := chartAt E c
  have ht : e x ∈ e.target := e.map_source hc
  have htend : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hc] using (e.continuousAt_symm ht).tendsto
  refine ⟨(analyticAt_symm_chart_iff c hc).mp hf, ?_, hs, ?_⟩
  · by_contra hh
    have hf0 : ∀ᶠ y in 𝓝 x, f y = 0 := by
      simpa only [not_frequently, not_ne_iff] using hh
    have he0 : (f ∘ e.symm) =ᶠ[𝓝 (e x)] 0 := htend.eventually hf0
    exact (ofAnalyticAt_ne_zero_iff hf).mp hr.ne_zero he0
  · intro g hg hzg
    have hg' : AnalyticAt ℂ (g ∘ e.symm) (e x) := (analyticAt_symm_chart_iff c hc).mpr hg
    have hz' : ∀ᶠ z in 𝓝 (e x), (f ∘ e.symm) z = 0 → (g ∘ e.symm) z = 0 := by
      filter_upwards [htend.eventually hs, htend.eventually hzg] with z hzs hzg' hzero
      exact hzg' (hzs.mpr hzero)
    obtain ⟨p, hp⟩ := dvd_germ_of_squarefree hf hg' hr hz'
    obtain ⟨q, hq, rfl⟩ := exists_rep p
    have he : (g ∘ e.symm) =ᶠ[𝓝 (e x)] (f ∘ e.symm) * q := by
      apply (ofAnalyticAt_eq_iff (hf := hg') (hg := hf.mul hq)).mp
      rw [ofAnalyticAt_mul (f ∘ e.symm) q hf hq]
      exact hp
    refine ⟨q ∘ e, ?_, ?_⟩
    · apply (analyticAt_symm_chart_iff c hc).mp
      apply hq.congr
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      change q z = q (e (e.symm z))
      rw [e.right_inv hz]
    · have he' := (e.continuousAt hc).tendsto.eventually he
      filter_upwards [he', e.open_source.mem_nhds hc] with y hy hys
      simpa only [Function.comp_def, Pi.mul_apply, e.left_inv hys] using hy

end ComplexGeometry
