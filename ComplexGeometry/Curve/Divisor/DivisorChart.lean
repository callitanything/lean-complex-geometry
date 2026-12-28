module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import Mathlib.Topology.LocallyFinsupp
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Local equations for an integral divisor on a smooth curve

At a centre of multiplicity zero the equation is one. For negative
multiplicity the local equation is used only off the centre.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [T1Space B]
  (D : Function.locallyFinsupp B ℤ) {a b x : B}

/-- A chart with no other point of the support. -/
def domain (a : B) : Opens B :=
  ⟨(chartAt ℂ a).source ∩ interior {y | y = a ∨ D y = 0},
    (chartAt ℂ a).open_source.inter isOpen_interior⟩

theorem mem_domain (a : B) : a ∈ domain D a := by
  refine ⟨mem_chart_source ℂ a, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hp := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp D.eq_zero_codiscreteWithin)
    a (mem_univ a)
  have hh : ∀ᶠ y in 𝓝[≠] a, D y = 0 := hp.mono fun y hy ↦ hy (mem_univ y)
  have hh' := eventually_nhdsWithin_iff.mp hh
  filter_upwards [hh'] with y hy
  by_cases h : y = a
  · exact Or.inl h
  · exact Or.inr (hy (by simpa using h))

omit [T1Space B] in
theorem eq_zero_of_mem_domain (hx : x ∈ domain D a) (hne : x ≠ a) : D x = 0 := by
  exact ((interior_subset hx.2).resolve_left hne)

/-- A chart equation, interpreted away from poles. -/
def equation (a x : B) : ℂ := curveParameter a x ^ D a

omit [T1Space B] in
theorem equation_ne_zero (ha : x ∈ domain D a) (hb : x ∈ domain D b) (hab : a ≠ b) :
    equation D a x ≠ 0 := by
  by_cases hx : x = a
  · subst x
    have hzero : D a = 0 := eq_zero_of_mem_domain D hb hab
    simp [equation, hzero]
  · exact zpow_ne_zero _ ((curveParameter_eq_zero_iff ha.1).not.mpr hx)

omit [T1Space B] in
theorem contMDiffAt_equation [IsManifold 𝓘(ℂ) ∞ B]
    (ha : x ∈ domain D a) (hb : x ∈ domain D b) (hab : a ≠ b) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (equation D a) x := by
  by_cases hx : x = a
  · subst x
    have hzero : D a = 0 := eq_zero_of_mem_domain D hb hab
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y ↦ curveParameter a y ^ D a) a
    simp only [hzero, zpow_zero]
    exact contMDiffAt_const
  · have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter a) x :=
      (contMDiffOn_curveParameter a x ha.1).contMDiffAt
        ((chartAt ℂ a).open_source.mem_nhds ha.1)
    have hp0 : curveParameter a x ≠ 0 := (curveParameter_eq_zero_iff ha.1).not.mpr hx
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y ↦ curveParameter a y ^ D a) x
    cases h : D a with
    | ofNat n => simpa [h] using hp.pow n
    | negSucc n =>
      simpa [h, zpow_negSucc] using (hp.pow (n + 1)).inv₀ (pow_ne_zero _ hp0)

end ComplexGeometry.CurveDivisor
