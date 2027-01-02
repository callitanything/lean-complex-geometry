module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.Curve.Germ.CurvePole
public import ComplexGeometry.LineBundle.Morphism.Basic

/-!
# Meromorphic multipliers of maps of divisor lines

The preferred frames compute the multiplier on the punctured
neighborhood of every point. The zero map is included with infinite
order. No compactness is required.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open TauCeti.RiemannSurface

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] (D E : Function.locallyFinsupp B ℤ)

/-- The source divisor contributes zeros and the target divisor allows poles. -/
theorem hom_pole_bound (a : (line D).Hom (line E)) (x : B) :
    CurveMeromorphicAt a.val x ∧
      ((D x - E x : ℤ) : WithTop ℤ) ≤ curveMeromorphicOrderAt a.val x := by
  let H := (line D).homLine (line E)
  have hlocal : ∀ᶠ y in 𝓝[≠] x,
      H.coeff a.val (H.indexAt x) y =
        curveParameter x y ^ (E x - D x) * a.val y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((domain D x).isOpen.mem_nhds (mem_domain D x)),
      mem_nhdsWithin_of_mem_nhds ((domain E x).isOpen.mem_nhds (mem_domain E x)),
      self_mem_nhdsWithin] with y hyD hyE hyne
    have hyx : y ≠ x := by simpa using hyne
    have hD : D y = 0 := eq_zero_of_mem_domain D hyD hyx
    have hE : E y = 0 := eq_zero_of_mem_domain E hyE hyx
    have hz : curveParameter x y ≠ 0 := (curveParameter_eq_zero_iff hyD.1).not.mpr hyx
    change ((line D).homLine (line E)).coeff a.val (x, x) y = _
    rw [LineCocycle.homLine_coeff]
    change (factor E y x y * a.val y) / factor D y x y = _
    have hd : factor D y x y = curveParameter x y ^ D x := by
      simp [factor, equation, hyx, hD]
    have he : factor E y x y = curveParameter x y ^ E x := by
      simp [factor, equation, hyx, hE]
    rw [hd, he, zpow_sub₀ hz]
    ring
  have hg := H.mem_sections_iff_at_index.mp a.property x
  have hh := (curveMeromorphicAt_pole_iff (f := a.val)
    (b := x) (d := E x - D x)).mpr ⟨H.coeff a.val (H.indexAt x), hg, hlocal⟩
  simpa using hh

variable [ConnectedSpace B]

theorem existsUnique_meromorphic_multiplier (a : (line D).Hom (line E)) :
    ∃! f : MeromorphicFunction B,
      (∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x f) ∧
      ∀ x, f.finitePart =ᶠ[𝓝[≠] x] a.val := by
  have ha : ∀ x, TauCeti.RiemannSurface.MeromorphicAt a.val x := by
    intro x
    simpa only [CurveMeromorphicAt, TauCeti.RiemannSurface.meromorphicAt_def] using
      (hom_pole_bound D E a x).1
  let f := MeromorphicFunction.ofMeromorphic ha
  have hf (x : B) : f.finitePart =ᶠ[𝓝[≠] x] a.val :=
    MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq ha x
  refine ⟨f, ⟨?_, hf⟩, ?_⟩
  · intro x
    have ho := TauCeti.RiemannSurface.meromorphicOrderAt_congr (hf x)
    rw [MeromorphicFunction.order_apply, ho]
    simpa only [curveMeromorphicOrderAt, TauCeti.RiemannSurface.meromorphicOrderAt_def] using
      (hom_pole_bound D E a x).2
  · intro g hg
    apply MeromorphicFunction.eq_of_eventuallyEq_finitePart
    intro x
    exact (hg.2 x).trans (hf x).symm

end ComplexGeometry.CurveDivisor
