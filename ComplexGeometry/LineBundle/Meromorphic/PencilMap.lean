module

public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.LineBundle.Section.Ratio
public import ComplexGeometry.LineBundle.Section.Identity

/-!
# The map to the Riemann sphere of a pencil without base points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace LineCocycle

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  (s t : L.sections) (h : commonZeros s t = ∅) {x : M}

open scoped Classical in
/-- Use the numerator over the denominator in the finite chart. -/
def pencilMap (_ : commonZeros s t = ∅) (x : M) : RiemannSphere :=
  if t.val x = 0 then infinity else ↑(s.val x / t.val x)

theorem pencilMap_eq_infinity_iff : pencilMap s t h x = infinity ↔ t.val x = 0 := by
  by_cases ht : t.val x = 0 <;> simp [pencilMap, ht, infinity]

theorem pencilMap_finite (ht : t.val x ≠ 0) :
    pencilMap s t h x = ↑(s.val x / t.val x) := ite_eq_right ht

theorem pencilMap_reciprocal (hs : s.val x ≠ 0) :
    pencilMap s t h x = reciprocal ↑(t.val x / s.val x) := by
  by_cases ht : t.val x = 0
  · rw [(pencilMap_eq_infinity_iff s t h).mpr ht, ht, zero_div, reciprocal_zero]
  · rw [pencilMap_finite s t h ht, reciprocal_coe (div_ne_zero ht hs), inv_div]

include h in
theorem numerator_ne_zero_of_denominator_zero (ht : t.val x = 0) : s.val x ≠ 0 := by
  intro hs
  have hh : x ∈ commonZeros s t := ⟨hs, ht⟩
  rw [h] at hh
  exact hh.elim

theorem pencilMap_eq_coe_iff (c : ℂ) :
    pencilMap s t h x = ↑c ↔ s.val x = c * t.val x := by
  by_cases ht : t.val x = 0
  · have hs := numerator_ne_zero_of_denominator_zero s t h ht
    rw [(pencilMap_eq_infinity_iff s t h).mpr ht, ht, mul_zero]
    simp [hs, infinity]
  rw [pencilMap_finite s t h ht, OnePoint.coe_injective.eq_iff, div_eq_iff ht]

theorem contMDiff_pencilMap : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (pencilMap s t h) := by
  intro x
  by_cases ht : t.val x = 0
  · have hs := numerator_ne_zero_of_denominator_zero s t h ht
    have hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ atInfinity.symm (t.val x / s.val x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas infinity)
        (by rw [atInfinity_target]; trivial)
    apply (hi.comp x (L.contMDiffAt_div t s hs)).congr_of_eventuallyEq
    filter_upwards [(isOpen_nonzero s).mem_nhds hs] with y hy
    exact pencilMap_reciprocal s t h hy
  · have hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ affine.symm (s.val x / t.val x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (↑(0 : ℂ) : RiemannSphere))
        (mem_univ _)
    apply (hi.comp x (L.contMDiffAt_div s t ht)).congr_of_eventuallyEq
    filter_upwards [(isOpen_nonzero t).mem_nhds ht] with y hy
    exact pencilMap_finite s t h hy

end LineCocycle

end ComplexGeometry
