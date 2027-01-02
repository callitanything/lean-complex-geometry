module

import ComplexGeometry.Manifold.Extension.LocalPowerRoot
import ComplexGeometry.Algebra.Lattice.Complex.PeriodWeights
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A holomorphic local scale for two compatible weighted functions
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B] {b : B}

private theorem exists_scale_of_unit {u : B → ℂ} {m : ℕ} (hm : 0 < m)
    (hu : ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u c ∧ u c ≠ 0)
    {x : ℂ} (hx : x ≠ 0) :
    ∃ a : B → ℂ, ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a c ∧ a c ≠ 0 ∧
      a c ^ m * u c = x := by
  obtain ⟨a,ha⟩ := exists_local_power_root (g := fun c ↦ x / u c) hm
    (hu.mono fun _ h ↦ contMDiffAt_const.div₀ h.1 h.2) (div_ne_zero hx hu.self_of_nhds.2)
  exact ⟨a,(ha.and hu).mono fun c h ↦ ⟨h.1.1,h.1.2.1,(div_eq_iff h.2.2).mp h.1.2.2.symm |>.symm⟩⟩

/-- The fourth and sixth powers are prescribed simultaneously. Either
of the given coordinates may vanish. -/
theorem exists_local_period_scale {u v : B → ℂ} {x y : ℂ}
    (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u c ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v c ∧
      (u c ≠ 0 ∨ v c ≠ 0) ∧ x ^ 3 * v c ^ 2 = u c ^ 3 * y ^ 2) :
    ∃ a : B → ℂ, ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a c ∧ a c ≠ 0 ∧
      a c ^ 4 * u c = x ∧ a c ^ 6 * v c = y := by
  have hz := h.mono fun c hc ↦ weighted_zeros hxy hc.2.2.1 hc.2.2.2
  by_cases hx : x = 0
  · have hy := hxy.resolve_left (not_not.mpr hx)
    obtain ⟨a,ha⟩ := exists_scale_of_unit (u := v) (m := 6) (by decide)
      ((h.and hz).mono fun _ hc ↦ ⟨hc.1.2.1,hc.2.2.not.mpr hy⟩) hy
    refine ⟨a,(ha.and hz).mono fun c hc ↦ ⟨hc.1.1,hc.1.2.1,?_,hc.1.2.2⟩⟩
    rw [hc.2.1.mpr hx,hx,mul_zero]
  by_cases hy : y = 0
  · obtain ⟨a,ha⟩ := exists_scale_of_unit (u := u) (m := 4) (by decide)
      ((h.and hz).mono fun _ hc ↦ ⟨hc.1.1,hc.2.1.not.mpr hx⟩) hx
    refine ⟨a,(ha.and hz).mono fun c hc ↦ ⟨hc.1.1,hc.1.2.1,hc.1.2.2,?_⟩⟩
    rw [hc.2.2.mpr hy,hy,mul_zero]
  have h₀ := hz.self_of_nhds
  obtain ⟨a,ha⟩ := exists_local_power_root (g := fun c ↦ u c * y / (v c * x)) (m := 2)
    (by decide) ((h.and hz).mono fun c hc ↦ (hc.1.1.mul contMDiffAt_const).div₀
      (hc.1.2.1.mul contMDiffAt_const) (mul_ne_zero (hc.2.2.not.mpr hy) hx))
    (div_ne_zero (mul_ne_zero (h₀.1.not.mpr hx) hy) (mul_ne_zero (h₀.2.not.mpr hy) hx))
  refine ⟨a,?_⟩
  filter_upwards [ha,h,hz] with c hc he hn
  exact ⟨hc.1,hc.2.1,powers_of_weight_ratio hx hy (hn.2.not.mpr hy) he.2.2.2 hc.2.2⟩

end ComplexGeometry
