module

import ComplexGeometry.Manifold.Modification.FiberVanishing
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Fibration.RegularFiber.FiberPullback
import ComplexGeometry.Curve.Germ.CurveDivisibility
import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# Testing isolation after normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)
variable [IsManifold 𝓘(ℂ) ∞ B] [T1Space B] {g : X → ℂ}
  (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)

theorem isolated_iff_fiberPullback_ne_zero :
    (∀ᶠ y in 𝓝 x, y ∈ S → g y = 0 → y = x) ↔
      ∀ a : ↥(i ⁻¹' {x}), fiberPullback h.holomorphic x (ofFun hg) a ≠ 0 := by
  constructor
  · rintro hi ⟨a,ha⟩ hh
    change i a = x at ha
    subst x
    have hz := (pullbackAt_ofFun_eq_zero_iff h.holomorphic hg (b := a) rfl).mp hh
    have : (𝓝[≠] a).NeBot := nhdsNE_neBot_curve a
    obtain ⟨z,hn,hz',h'⟩ := ((h.eventually_ne a).and
      ((hz.and ((h.holomorphic a).continuousAt.eventually hi)).filter_mono
        nhdsWithin_le_nhds)).exists
    exact hn (h' (h.mem _) hz')
  · intro hi
    have hz : ∀ a ∈ i ⁻¹' {x}, ∀ᶠ z in 𝓝 a, g (i z) = 0 → i z = x := by
      intro a ha
      change i a = x at ha
      subst x
      have hn : curveOrderAt (g ∘ i) a ≠ ⊤ := fun he ↦ hi ⟨a,rfl⟩
        ((pullbackAt_ofFun_eq_zero_iff h.holomorphic hg (b := a) rfl).mpr
          (curveOrderAt_eq_top.mp he))
      have he := eventually_ne_zero_of_curveOrderAt_ne_top (hg.comp a (h.holomorphic a)) hn
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hne hzero
      exact congrArg i (by_contra fun hza ↦ hne hza hzero)
    filter_upwards [h.proper.isClosedMap.eventually_nhds_fiber x hz] with y hy hmem
    obtain ⟨a,rfl⟩ := h.exists_point hmem
    exact hy a rfl

end IsCurveNormalization

end ComplexGeometry
