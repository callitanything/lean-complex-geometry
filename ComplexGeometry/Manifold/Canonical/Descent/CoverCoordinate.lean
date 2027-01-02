module

import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Manifold.Derivative.MapJacobian

/-!
# Volume coefficients computed in local coordinates on a covering

The covering domain is a topological space. The coordinates on it
give local holomorphic parametrizations of the target. Comparing two
parametrizations across a deck transformation gives the multiplier
on their local volume forms.
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E Y]
  {p : X → Y} {x : X} {e d : X ≃ E}

/-- A bijection giving local coordinates near x. All three conditions
are imposed only on a neighborhood of x. -/
def IsCoverCoordinate (p : X → Y) (e : X ≃ E) (x : X) : Prop :=
  ∀ᶠ z in 𝓝 x, ContinuousAt e z ∧ ContinuousAt e.symm (e z) ∧
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (p ∘ e.symm) (e z)

namespace IsCoverCoordinate

theorem eventually (h : IsCoverCoordinate p e x) :
    ∀ᶠ z in 𝓝 x, IsCoverCoordinate p e z := eventually_eventually_nhds.mpr h

theorem continuousAt (h : IsCoverCoordinate p e x) : ContinuousAt e x :=
  (Filter.Eventually.self_of_nhds h).1

theorem continuousAt_symm (h : IsCoverCoordinate p e x) : ContinuousAt e.symm (e x) :=
  (Filter.Eventually.self_of_nhds h).2.1

theorem chart (h : IsCoverCoordinate p e x) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (p ∘ e.symm) (e x) :=
  (Filter.Eventually.self_of_nhds h).2.2

end IsCoverCoordinate

/-- Local multiplier for pulling back a top form to the parameter space. -/
def coverJacobian [IsManifold 𝓘(ℂ, E) ∞ Y] (p : X → Y) (e : X ≃ E) (x : X) :=
  mapJacobian E (p ∘ e.symm) (e x) (p x) (e x)

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

namespace IsCoverCoordinate

theorem ne_zero (h : IsCoverCoordinate p e x) : coverJacobian p e x ≠ 0 := by
  apply mapJacobian_ne_zero h.chart (mem_chart_source E _)
  simp

theorem compare (h : IsCoverCoordinate p e x) {g : X → X} (hg : ContinuousAt g x)
    (he : ∀ z, p (g z) = p z) (hd : IsCoverCoordinate p d (g x)) :
    DifferentiableAt ℂ (d ∘ g ∘ e.symm) (e x) ∧
      coverJacobian p e x = coverJacobian p d (g x) * jacobian (d ∘ g ∘ e.symm) (e x) := by
  let a := d ∘ g ∘ e.symm
  have ha : a (e x) = d (g x) := by simp [a]
  have hcomp : (p ∘ d.symm) ∘ a = p ∘ e.symm := by funext z; simp [a, he]
  have hc : ContinuousAt a (e x) := (hd.continuousAt.comp hg).comp_of_eq
    h.continuousAt_symm (e.symm_apply_apply x)
  have hm : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (p ∘ d.symm) (a (e x)) := ha.symm ▸ hd.chart
  have hf := (isLocalDiffeomorphAt_of_lift hm h.chart hc (EventuallyEq.of_eq hcomp)).contMDiffAt
  refine ⟨(hf.mdifferentiableAt (by simp)).differentiableAt, ?_⟩
  have hJ := mapJacobian_comp hf hm.contMDiffAt
  have hj : mapJacobian E a (e x) (a (e x)) (e x) = jacobian a (e x) := rfl
  rw [hcomp, hj, ha, comp_apply, d.symm_apply_apply, he] at hJ
  unfold coverJacobian
  rw [he]
  exact hJ

theorem transition_mul_inv (h : IsCoverCoordinate p e x)
    {q : Y} (hq : p x ∈ (chartAt E q).source) (z : E) :
    transition E (p x) q (p x) * (coverJacobian p e x)⁻¹ =
      (mapJacobian E (p ∘ e.symm) z q (e x))⁻¹ := by
  have hm : (p ∘ e.symm) (e x) = p x := by simp
  have hy : (p ∘ e.symm) (e x) ∈ (chartAt E (p x)).source := by rw [hm]; exact mem_chart_source _ _
  have hq' : (p ∘ e.symm) (e x) ∈ (chartAt E q).source := by rwa [hm]
  have hj : coverJacobian p e x = transition E (p x) q (p x) *
      mapJacobian E (p ∘ e.symm) z q (e x) := by
    have he := mapJacobian_change_target h.chart.contMDiffAt (mem_chart_source E (e x)) hy hq'
    rw [hm] at he
    exact he
  have hne : mapJacobian E (p ∘ e.symm) z q (e x) ≠ 0 :=
    mapJacobian_ne_zero h.chart (mem_chart_source E (e x)) hq'
  apply mul_right_cancel₀ hne
  rw [inv_mul_cancel₀ hne, mul_right_comm, ← hj, mul_inv_cancel₀ h.ne_zero]

variable [FiniteDimensional ℂ E]

theorem inv_jacobian_regular (h : IsCoverCoordinate p e x)
    {q : Y} (hq : p x ∈ (chartAt E q).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun u ↦ (mapJacobian E (p ∘ e.symm) (e x) q u)⁻¹) (e x) := by
  have hy : (p ∘ e.symm) (e x) ∈ (chartAt E q).source := by simpa using hq
  exact (contMDiffAt_mapJacobian h.chart.contMDiffAt (mem_chart_source E _) hy).inv₀
    (mapJacobian_ne_zero h.chart (mem_chart_source E _) hy)

end IsCoverCoordinate

end ComplexGeometry
