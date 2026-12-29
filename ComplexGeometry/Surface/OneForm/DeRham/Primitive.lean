module

public import ComplexGeometry.Analysis.Poincare.ComplexPrimitive
public import ComplexGeometry.Surface.OneForm.DeRham.AxisPrimitive
public import ComplexGeometry.Surface.OneForm.DeRham.Exterior

/-!
# Local exactness in positive degrees on the model complex plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : Basis (Fin 2) ℂ E)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


theorem exists_primitive_one {α : E → E →L[ℂ] ℂ} {a : E}
    (h : ∀ᶠ y in 𝓝 a, ContDiffAt ℂ ∞ α y ∧ exterior e α y = 0) :
    ∃ g : E → ℂ, ∀ᶠ y in 𝓝 a, ContDiffAt ℂ ∞ g y ∧ fderiv ℂ g y = α y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  have hs' : ∀ y ∈ ball a r, ContDiffAt ℂ ∞ α y ∧ exterior e α y = 0 := fun _ hy ↦ hs hy
  obtain ⟨g,hg⟩ := exists_complex_primitive_of_symmetric (convex_ball a r) isOpen_ball
    (fun y hy ↦ ((hs' y hy).1.differentiableAt (by simp)).differentiableWithinAt)
    (fun y hy ↦ (exterior_eq_zero_iff e).1 (hs' y hy).2)
  have hcont : ContDiffOn ℂ ∞ g (ball a r) := by
    refine (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mpr
      ⟨fun y hy ↦ (hg y hy).differentiableAt.differentiableWithinAt,?_⟩
    exact (show ContDiffOn ℂ ∞ α (ball a r) from
      fun y hy ↦ (hs' y hy).1.contDiffWithinAt).congr (fun y hy ↦ (hg y hy).fderiv)
  exact ⟨g,(eventually_mem_set.mpr (ball_mem_nhds a hr)).mono fun y hy ↦
    ⟨hcont.contDiffAt (isOpen_ball.mem_nhds hy),(hg y hy).fderiv⟩⟩

theorem exists_primitive_two [FiniteDimensional ℂ E] {f : E → ℂ} {a : E}
    (h : ∀ᶠ y in 𝓝 a, ContDiffAt ℂ ∞ f y) :
    ∃ α : E → E →L[ℂ] ℂ, ∀ᶠ y in 𝓝 a, ContDiffAt ℂ ∞ α y ∧ exterior e α y = f y := by
  obtain ⟨g,hg⟩ := exists_axis_primitive (v := e 0) h (e.coord 0).toContinuousLinearMap
    (by simp [Basis.coord_apply])
  let p := (e.coord 1).toContinuousLinearMap
  let α : E → E →L[ℂ] ℂ := fun y ↦ g y • p
  refine ⟨α,?_⟩
  filter_upwards [hg] with y hy
  have ha : ContDiffAt ℂ ∞ α y := hy.1.smul contDiffAt_const
  refine ⟨ha, ?_⟩
  have he (v w : E) : fderiv ℂ α y v w = fderiv ℂ (fun z ↦ α z w) y v := by
    rw [fderiv_clm_apply (ha.differentiableAt (by simp)) (differentiableAt_const w)]
    simp
  have h₁ : (fun z ↦ α z (e 1)) = g := by ext; simp [α,p,Basis.coord_apply]
  have h₀ : (fun z ↦ α z (e 0)) = fun _ ↦ 0 := by ext; simp [α,p,Basis.coord_apply]
  rw [exterior,he,he (e 1),h₁,h₀,hy.2]
  simp

end ComplexGeometry.HolomorphicDeRham
