module

public import ComplexGeometry.Fibration.RegularFiber.FiberPullback
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Vanishing of germs along a closed holomorphic image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  {f : M → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)

namespace holomorphicGerms

theorem pullbackAt_ofFun_eq_zero_iff (e : i b = x) :
    pullbackAt hi e (ofFun hf) = 0 ↔ ∀ᶠ z in 𝓝 b, f (i z) = 0 := by
  subst x
  exact ofFun_eq_iff (hf.comp b (hi b)) (contMDiffAt_const (c := (0 : ℂ)))

theorem fiberPullback_ofFun_eq_zero_iff (hc : IsClosedMap i) :
    fiberPullback hi x (ofFun hf) = 0 ↔ ∀ᶠ y in 𝓝 x, y ∈ range i → f y = 0 := by
  constructor
  · intro he
    have hz : ∀ z ∈ i ⁻¹' {x}, ∀ᶠ c in 𝓝 z, f (i c) = 0 :=
      fun z h ↦ (pullbackAt_ofFun_eq_zero_iff hi hf (show i z = x from h)).mp
        (congrFun he ⟨z,h⟩)
    filter_upwards [hc.eventually_nhds_fiber x hz] with y hy
    rintro ⟨z,rfl⟩
    exact hy z rfl
  · intro h
    funext z
    apply (pullbackAt_ofFun_eq_zero_iff hi hf (show i z.val = x from z.property)).mpr
    have ht : Tendsto i (𝓝 z.val) (𝓝 x) := by
      conv_rhs => rw [← show i z.val = x from z.property]
      exact (hi z.val).continuousAt
    exact (ht.eventually h).mono fun a ha ↦ ha (mem_range_self a)

end holomorphicGerms

open holomorphicGerms

theorem IsReducedEquationAt.fiberPullback_eq_zero_iff
    (hr : IsReducedEquationAt E (range i) f x) (hc : IsClosedMap i) (u : holomorphicGerms E x) :
    fiberPullback hi x u = 0 ↔ ofFun hr.regular ∣ u := by
  constructor
  · obtain ⟨g,hg,rfl⟩ := exists_rep u
    intro hu
    obtain ⟨p,hp,he⟩ := hr.divides g hg ((fiberPullback_ofFun_eq_zero_iff hi hg hc).mp hu)
    exact ⟨ofFun hp,(ofFun_eq_iff hg (hr.regular.mul hp)).mpr he⟩
  · rintro ⟨p,rfl⟩
    have hz : fiberPullback hi x (ofFun hr.regular) = 0 :=
      (fiberPullback_ofFun_eq_zero_iff hi hr.regular hc).mpr
        (hr.support.mono fun _ h ↦ h.mp)
    rw [map_mul,hz,zero_mul]

end ComplexGeometry
