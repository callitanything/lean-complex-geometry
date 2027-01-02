module

import ComplexGeometry.Topology.FiberBundle.Transport.HomologyFamilies
public import ComplexGeometry.Topology.Period.Path.LocalPeriodTest
import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianWinding
public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic

/-!
# Deforming meridians and shrinking to the center

A continuous family of punctured disks over a path connected parameter
space has a single meridian in homology. Near any point where the
period vanishes locally, a continuous filling has zero period.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace UpperDisc

variable {X : Type} [TopologicalSpace X]

theorem meridian_eq_of_homotopic {j k : C(disc, X)} (h : j.Homotopic k) :
    meridian j = meridian k := by
  unfold meridian
  rw [← hurewicz_map, ← hurewicz_map, FirstHomology.map_eq_of_homotopic h]

theorem meridian_eq_of_family {B : Type*} [TopologicalSpace B] [PathConnectedSpace B]
    (e : C(disc × B, X)) (b c : B) :
    meridian (⟨fun z ↦ e (z, b), by fun_prop⟩ : C(disc, X)) =
    meridian (⟨fun z ↦ e (z, c), by fun_prop⟩ : C(disc, X)) := by
  let p := PathConnectedSpace.somePath b c
  let H : C(unitInterval × disc, X) :=
    ⟨fun v ↦ e (v.2, p v.1), e.continuous.comp (continuous_snd.prodMk (p.continuous.comp continuous_fst))⟩
  apply meridian_eq_of_homotopic
  refine ⟨⟨H, ?_, ?_⟩⟩
  · intro z
    change e (z, p 0) = e (z, b)
    rw [p.source]
  · intro z
    change e (z, p 1) = e (z, c)
    rw [p.target]

theorem period_meridian_eq_zero {R : Type*} [AddCommGroup R] {U : Set X}
    {L : FirstHomology U →+ R} {x : X} (hx : LocallyZeroPeriodAt U L x) (j : C(disc, U))
    (hj : Tendsto (fun t ↦ (j t).val) (comap (Subtype.val : disc → ℂ) (𝓝 0)) (𝓝 x)) :
    L (meridian j) = 0 := by
  unfold LocallyZeroPeriodAt at hx
  obtain ⟨D, hD, hzero⟩ := hx
  have hevent : ∀ᶠ z : ℂ in 𝓝 0, ∀ w : disc, (w : ℂ) = z → (j w).val ∈ D :=
    Filter.eventually_comap.mp (hj.eventually hD)
  have he := Singular.Winding.eventually_roundMap hevent
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrl, hrp⟩ := (he.and (hlt.and hpos)).exists
  let p : Path (1 : Circle) 1 := {
    toFun := fun u ↦ Circle.exp (2 * Real.pi * u)
    continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
    source' := by simp
    target' := by
      apply Subtype.ext
      simp [Circle.coe_exp, Complex.exp_two_pi_mul_I] }
  have hp : ∀ u, p u = Circle.exp (2 * Real.pi * u) := fun _ ↦ rfl
  let k := j.comp (circleAt hrp hrl)
  have hpath : ∀ t, ((p.map k.continuous) t).val ∈ D := by
    intro t
    exact hr (p t) (circleAt hrp hrl (p t)) rfl
  have hz := hzero (k 1) (p.map k.continuous) hpath
  rw [meridian_eq_map_circleAt hrp hrl j p hp, hurewicz_map]
  exact hz

end UpperDisc

end ComplexGeometry
