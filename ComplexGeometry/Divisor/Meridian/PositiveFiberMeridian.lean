module

import ComplexGeometry.Fibration.Parameter.FiberMeridianWinding
import ComplexGeometry.AnalyticSet.Meridian.Kernel.IntegralMeridianKernel
import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicPeriod
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Topology.Winding.Period
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.Topology.Cohomology.Rational.RationalKernel

/-!
# A unique positive integral meridian and its projected winding
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Singular

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [ConnectedSpace M] (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (b : B) {V : Opens B}
  (hv : ∀ y, y ∈ V ↔ y ≠ b)
  (t : C(B, ℂ)) (ht : ∀ y, t y = 0 ↔ y = b)
  (D : RootPresentation E (t ∘ p))

include hv ht in
theorem RootPresentation.exists_fiberMeridian_of_irreducible
    (hr : D.IsReduced) (hk : IsCompact (p ⁻¹' {b})) (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b}))
    (hn : ∃ x, p x ≠ b) :
    let W := fiberTube hp.continuous V
    let π := (⟨p, hp.continuous⟩ : C(M, B)).restrictPreimage V
    let i : C(W, M) := ⟨Subtype.val, continuous_subtypeVal⟩
    ∃ u : FirstHomology W,
      componentMeridians E (p ⁻¹' {b}) W (p ⁻¹' {b}) = {u} ∧
      (FirstHomology.map i).ker = AddSubgroup.closure {u} ∧
      LinearMap.ker (RationalHomology.map i 1) = Submodule.span ℚ {IntegralHomology.toRational W 1 u} ∧
      Winding.periods (t.comp (ContinuousMap.subtypeVal (V : Set B)))
        (fun y h ↦ (hv y.val).mp y.property ((ht y.val).mp h))
        (FirstHomology.map π u) = (D.multiplicity : ℤ) := by
  let W := fiberTube hp.continuous V
  let π := (⟨p, hp.continuous⟩ : C(M, B)).restrictPreimage V
  let i : C(W, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hV : ∀ x, x ∈ W ↔ x ∉ p ⁻¹' {b} := by
    intro x
    change p x ∈ V ↔ p x ∉ ({b} : Set B)
    simpa only [Set.mem_singleton_iff] using hv (p x)
  obtain ⟨u, hu, hker, hsub⟩ := (isAnalyticHypersurface_fiber hp hn).exists_integralMeridian_ker hV hk hi
  let w : FirstHomology W →+ ℤ :=
    (Winding.periods (t.comp (ContinuousMap.subtypeVal (V : Set B)))
      (fun y h ↦ (hv y.val).mp y.property ((ht y.val).mp h))).toAddMonoidHom.comp
      (FirstHomology.map π)
  have hw (v : FirstHomology W)
      (hv' : v ∈ componentMeridians E (p ⁻¹' {b}) W (p ⁻¹' {b})) :
      w v = (D.multiplicity : ℤ) :=
    D.winding_fiberMeridian hp.continuous b hv t ht hr hv'
  have hwn : w u ≠ 0 := by
    rw [hw u hu]
    exact_mod_cast D.positive.ne'
  have hsingle : componentMeridians E (p ⁻¹' {b}) W (p ⁻¹' {b}) = {u} := by
    ext v
    constructor
    · intro hv'
      have hvker := hsub hv'
      rw [hker] at hvker
      exact Set.mem_singleton_iff.mpr (eq_of_mem_cyclic_of_period_eq w hvker
        ((hw v hv').trans (hw u hu).symm) hwn)
    · intro hv'
      exact (Set.mem_singleton_iff.mp hv') ▸ hu
  have hrat : LinearMap.ker (RationalHomology.map i 1) =
      Submodule.span ℚ {IntegralHomology.toRational W 1 u} := by
    simpa only [Set.image_singleton] using RationalHomology.ker_map_eq_span (f := i) (n := 1) hker
  exact ⟨u, hsingle, hker, hrat, hw u hu⟩

end ComplexGeometry
