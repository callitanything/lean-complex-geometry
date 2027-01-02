module

import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscTube
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Fibers of a root after filling the central value
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace UpperDisc

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {f : X → ℂ} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
  (hr : range f = Metric.ball (0 : ℂ) 1)

include hr

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem image_fiber_of_extension {r : fiberTube hf.continuous disc → disc} {F : X → ℂ}
    {n : ℕ} (he : ∀ x, F x ^ n = f x)
    (ha : ∀ x : fiberTube hf.continuous disc, F x.val = (r x).val) (y : disc) :
    (Subtype.val : fiberTube hf.continuous disc → X) '' (r ⁻¹' {y}) = F ⁻¹' {y.val} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (ha z).trans (congrArg Subtype.val hz)
  · intro hx
    have hn : f x ≠ 0 := by
      rw [← he x,show F x = y.val from hx]
      exact pow_ne_zero _ y.property.1
    let z : fiberTube hf.continuous disc := ⟨x,(mem_tube_iff_ne_zero hf hr x).mpr hn⟩
    exact ⟨z,Subtype.ext ((ha z).symm.trans hx),rfl⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem fibers_of_extension {r : fiberTube hf.continuous disc → disc} {F : X → ℂ}
    {n : ℕ} (hn : 0 < n) (he : ∀ x, F x ^ n = f x)
    (ha : ∀ x : fiberTube hf.continuous disc, F x.val = (r x).val)
    (hz : IsConnected (f ⁻¹' {0})) (hc : ∀ y, IsPathConnected (r ⁻¹' {y})) :
    range F = Metric.ball (0 : ℂ) 1 ∧ ∀ w, IsPreconnected (F ⁻¹' {w}) := by
  have hsub : range F ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨x,rfl⟩
    have hx : f x ∈ Metric.ball (0 : ℂ) 1 := hr ▸ mem_range_self x
    rw [← he, Metric.mem_ball,dist_zero_right,norm_pow,
      pow_lt_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at hx
    simpa [Metric.mem_ball] using hx
  have hconn (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : IsConnected (F ⁻¹' {w}) := by
    by_cases hw0 : w = 0
    · subst w
      have h0 : F ⁻¹' {0} = f ⁻¹' {0} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, ← he, pow_eq_zero_iff hn.ne']
      exact h0.symm ▸ hz
    let y : disc := ⟨w,hw0,by simpa [Metric.mem_ball] using hw⟩
    rw [← image_fiber_of_extension hf hr he ha y]
    exact (hc y).isConnected.image _ continuous_subtypeVal.continuousOn
  refine ⟨Subset.antisymm hsub ?_,fun w ↦ ?_⟩
  · intro w hw
    exact (hconn w hw).nonempty
  · by_cases hw : w ∈ Metric.ball (0 : ℂ) 1
    · exact (hconn w hw).isPreconnected
    have heq : F ⁻¹' {w} = ∅ := Set.eq_empty_of_forall_notMem
      fun x hx ↦ hw (hsub ⟨x,hx⟩)
    rw [heq]
    exact isPreconnected_empty

end UpperDisc

end ComplexGeometry
