module

public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Local biholomorphisms given by a shift on each vertical line
-/

public section

open Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

theorem isLocalDiffeomorphAt_fibre_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (j : E ≃L[ℂ] ℂ × ℂ) (u : ℂ) {b : ℂ → ℂ} (x : E)
    (h : ∀ᶠ z in 𝓝 (j x).1, DifferentiableAt ℂ b z) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (fun y ↦ j.symm ((j y).1 + u, (j y).2 + b (j y).1)) x := by
  classical
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp h
  have hba : ∀ w ∈ U, ContDiffAt ℂ ∞ b w := by
    have hb : DifferentiableOn ℂ b U := fun w hw ↦ (hU hw).differentiableWithinAt
    exact fun w hw ↦ (hb.analyticAt (hUo.mem_nhds hw)).contDiffAt
  let S : Set E := (fun y ↦ (j y).1) ⁻¹' U
  let T : Set E := (fun y ↦ (j y).1 - u) ⁻¹' U
  let a : E → E := fun y ↦ j.symm ((j y).1 + u, (j y).2 + b (j y).1)
  let c : E → E := fun y ↦ j.symm ((j y).1 - u, (j y).2 - b ((j y).1 - u))
  have hSo : IsOpen S := hUo.preimage (by fun_prop)
  have hTo : IsOpen T := hUo.preimage (by fun_prop)
  let d : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) E E ∞ :=
    { toPartialEquiv :=
        { toFun := a
          invFun := c
          source := S
          target := T
          map_source' := by intro w hw; simpa [S, T, a] using hw
          map_target' := by intro w hw; simpa [S, T, c] using hw
          left_inv' := by intro w hw; simp [a, c]
          right_inv' := by intro w hw; simp [a, c] }
      open_source := hSo
      open_target := hTo
      contMDiffOn_toFun := by
        apply contMDiffOn_iff_contDiffOn.mpr
        intro w hw
        have hb := hba (j w).1 hw
        have hc : ContDiffAt ℂ ∞ (fun y : E ↦ b (j y).1) w := by fun_prop
        have hh : ContDiffAt ℂ ∞ a w := by
          dsimp [a]
          fun_prop
        exact hh.contDiffWithinAt
      contMDiffOn_invFun := by
        apply contMDiffOn_iff_contDiffOn.mpr
        intro w hw
        have hb := hba ((j w).1 - u) hw
        have hc : ContDiffAt ℂ ∞ (fun y : E ↦ b ((j y).1 - u)) w := by fun_prop
        have hh : ContDiffAt ℂ ∞ c w := by
          dsimp [c]
          fun_prop
        exact hh.contDiffWithinAt }
  exact d.isLocalDiffeomorphAt _ _ _ hxU

end ComplexGeometry
