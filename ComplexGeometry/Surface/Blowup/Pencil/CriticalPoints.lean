module

import ComplexGeometry.Surface.Blowup.Pencil.CriticalChart
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
import ComplexGeometry.Surface.Blowup.Pencil.RatioCharts

/-!
# The blowdown bijects the critical sets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {y : PointBlowup e a}
variable (ha : commonZeros s t = {a})

include ha

theorem critical_iff :
    modelDifferential E ℂ D.projection y = 0 ↔
      blowdown e a y ≠ a ∧ sectionBracket s t (blowdown e a y) = 0 := by
  by_cases hy : blowdown e a y = a
  · exact iff_of_false (D.noncritical_exceptional hy) (fun h ↦ h.1 hy)
  rw [and_iff_right hy]
  by_cases hx : s.val (blowdown e a y) ≠ 0
  · obtain ⟨b,hb,he⟩ := D.reciprocal_chart hx
    rw [sectionBracket_zero_iff s t hx]
    exact D.critical_iff_chart hy (H.contMDiffAt_div t s hx) hb he
  have ht : t.val (blowdown e a y) ≠ 0 := by
    intro h
    have h' : blowdown e a y ∈ commonZeros s t := ⟨not_ne_iff.mp hx,h⟩
    rw [ha] at h'
    exact hy h'
  obtain ⟨b,hb,he⟩ := D.affine_chart ht
  rw [sectionBracket_swap t s,neg_eq_zero,sectionBracket_zero_iff t s ht]
  exact D.critical_iff_chart hy (H.contMDiffAt_div s t ht) hb he

theorem bijOn_critical :
    BijOn (blowdown e a) {y | modelDifferential E ℂ D.projection y = 0}
      {x | x ≠ a ∧ sectionBracket s t x = 0} := by
  refine ⟨fun y hy ↦ (D.critical_iff ha).mp hy,?_,?_⟩
  · intro y hy z hz h
    exact (away e a).injOn ((D.critical_iff ha).mp hy).1 ((D.critical_iff ha).mp hz).1 h
  · intro x hx
    obtain ⟨y,rfl⟩ := surjective_blowdown e a x
    exact ⟨y,(D.critical_iff ha).mpr hx,rfl⟩

end ComplexGeometry.PointBlowup.PencilResolution
