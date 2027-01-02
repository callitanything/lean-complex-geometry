module

import ComplexGeometry.Curve.Chart.CurveParameter
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
public import ComplexGeometry.Curve.Germ.CurveOrder

/-!
# Divisibility of holomorphic germs on a smooth complex curve

All quotients below are witnessed by holomorphic functions on a
neighborhood. A denominator is allowed to have a zero at the point.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {f g : B → ℂ} {b : B}

/-- Includes the case where both germs vanish identically. -/
theorem curveOrderAt_le_iff (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b) :
    curveOrderAt f b ≤ curveOrderAt g b ↔
      ∃ h : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ h b ∧ ∀ᶠ z in 𝓝 b, g z = h z * f z := by
  constructor
  · intro hle
    by_cases hfTop : curveOrderAt f b = ⊤
    · have hgTop : curveOrderAt g b = ⊤ := top_le_iff.mp (hfTop ▸ hle)
      refine ⟨fun _ ↦ 0, contMDiffAt_const, ?_⟩
      filter_upwards [curveOrderAt_eq_top.mp hgTop] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfTop
      obtain ⟨u, hu, hu0, hfu⟩ := (curveOrderAt_eq_natCast hf).mp hn.symm
      have hgn : (n : ℕ∞) ≤ curveOrderAt g b := hn ▸ hle
      obtain ⟨v, hv, hgv⟩ := (natCast_le_curveOrderAt hg).mp hgn
      refine ⟨fun z ↦ v z / u z, hv.div₀ hu hu0, ?_⟩
      filter_upwards [hfu, hgv, hu.continuousAt.eventually_ne hu0] with z hfz hgz huz
      rw [hfz, hgz]
      field_simp
  · rintro ⟨h, hh, he⟩
    have ho := curveOrderAt_congr he
    rw [curveOrderAt_mul hh hf] at ho
    rw [ho]
    exact le_add_self

/-- Equal order is equivalent to agreement up to multiplication by a unit. -/
theorem curveOrderAt_eq_iff (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b) :
    curveOrderAt f b = curveOrderAt g b ↔
      ∃ h : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ h b ∧ h b ≠ 0 ∧
        ∀ᶠ z in 𝓝 b, g z = h z * f z := by
  constructor
  · intro heq
    by_cases hfTop : curveOrderAt f b = ⊤
    · have hgTop : curveOrderAt g b = ⊤ := heq ▸ hfTop
      refine ⟨fun _ ↦ 1, contMDiffAt_const, one_ne_zero, ?_⟩
      filter_upwards [curveOrderAt_eq_top.mp hfTop, curveOrderAt_eq_top.mp hgTop] with z hfz hgz
      simp [hfz, hgz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfTop
      obtain ⟨u, hu, hu0, hfu⟩ := (curveOrderAt_eq_natCast hf).mp hn.symm
      obtain ⟨v, hv, hv0, hgv⟩ := (curveOrderAt_eq_natCast hg).mp (heq.symm.trans hn.symm)
      refine ⟨fun z ↦ v z / u z, hv.div₀ hu hu0, div_ne_zero hv0 hu0, ?_⟩
      filter_upwards [hfu, hgv, hu.continuousAt.eventually_ne hu0] with z hfz hgz huz
      rw [hfz, hgz]
      field_simp
  · rintro ⟨h, hh, hh0, he⟩
    have ho := curveOrderAt_congr he
    rw [curveOrderAt_mul hh hf, (curveOrderAt_eq_zero hh).mpr hh0, zero_add] at ho
    exact ho.symm

/-- A finite order makes the punctured germ nonvanishing. -/
theorem eventually_ne_zero_of_curveOrderAt_ne_top (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    (h : curveOrderAt f b ≠ ⊤) : ∀ᶠ z in 𝓝[≠] b, f z ≠ 0 := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  obtain ⟨u, hu, hu0, hfu⟩ := (curveOrderAt_eq_natCast hf).mp hn.symm
  have hun := hu.continuousAt.eventually_ne hu0
  have hchart : ∀ᶠ z in 𝓝 b, z ∈ (chartAt ℂ b).source :=
    (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)
  filter_upwards [hfu.filter_mono nhdsWithin_le_nhds,
    hun.filter_mono nhdsWithin_le_nhds,
    hchart.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzu hzc hne
  rw [hz]
  exact mul_ne_zero (pow_ne_zero _ (fun hh ↦ hne ((curveParameter_eq_zero_iff hzc).mp hh))) hzu

end ComplexGeometry
