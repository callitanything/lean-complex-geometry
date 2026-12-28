module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Inversion on the Riemann sphere

At zero and infinity the limits use the topology of the one-point
compactification.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

/-- The one-point compactification of the complex plane. -/
abbrev RiemannSphere := OnePoint ℂ

namespace RiemannSphere

/-- The extra point of the one-point compactification. -/
abbrev infinity : RiemannSphere := OnePoint.infty

/-- Inversion extended by exchanging zero with infinity. -/
def reciprocal (p : RiemannSphere) : RiemannSphere :=
  p.elim (↑(0 : ℂ)) (fun z ↦ if z = 0 then infinity else ↑(z⁻¹))

@[simp] theorem reciprocal_infinity : reciprocal infinity = ↑(0 : ℂ) := by
  rfl

@[simp] theorem reciprocal_zero : reciprocal ↑(0 : ℂ) = infinity := by
  simp [reciprocal]

theorem reciprocal_coe {z : ℂ} (hz : z ≠ 0) : reciprocal ↑z = ↑(z⁻¹) := by
  simp [reciprocal, hz]

theorem reciprocal_involutive : Involutive reciprocal := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
      by_cases hz : z = 0
      · subst z
        simp
      · rw [reciprocal_coe hz, reciprocal_coe (inv_ne_zero hz), inv_inv]

theorem continuous_reciprocal : Continuous reciprocal := by
  apply continuous_iff_continuousAt.mpr
  intro p
  induction p using OnePoint.rec with
  | infty =>
      apply OnePoint.continuousAt_infty'.mpr
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have ht := OnePoint.continuous_coe.continuousAt.tendsto.comp
        (Filter.tendsto_inv₀_cobounded (α := ℂ))
      apply ht.congr'
      filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
      exact (reciprocal_coe hz).symm
  | coe z =>
      apply OnePoint.continuousAt_coe.mpr
      by_cases hz : z = 0
      · subst z
        rw [continuousAt_iff_punctured_nhds]
        change Tendsto (reciprocal ∘ (fun x : ℂ ↦ (x : RiemannSphere)))
          (𝓝[≠] 0) (𝓝 (reciprocal ↑(0 : ℂ)))
        rw [reciprocal_zero]
        have ht := OnePoint.tendsto_coe_infty.comp (show Tendsto (Inv.inv : ℂ → ℂ)
            (𝓝[≠] 0) (Filter.coclosedCompact ℂ) by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact Filter.tendsto_inv₀_nhdsNE_zero)
        apply ht.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (reciprocal_coe hx).symm
      · have ht := OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
        apply ht.congr
        filter_upwards [(isOpen_ne.mem_nhds hz)] with x hx
        exact (reciprocal_coe hx).symm

def inversion : RiemannSphere ≃ₜ RiemannSphere where
  toFun := reciprocal
  invFun := reciprocal
  left_inv := reciprocal_involutive
  right_inv := reciprocal_involutive
  continuous_toFun := continuous_reciprocal
  continuous_invFun := continuous_reciprocal

end RiemannSphere

end ComplexGeometry
