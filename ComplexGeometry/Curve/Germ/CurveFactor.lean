module

import ComplexGeometry.Curve.Germ.CurveDivisibility
public import ComplexGeometry.Manifold.Function.Basic
public import ComplexGeometry.Curve.Germ.CurveOrder

/-!
# Holomorphic quotients at a specified point of a smooth curve

Local division and pointwise division off the zero locus give a
single holomorphic function. The same argument works in an open
of a larger curve, with the induced coordinates.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {b : B}

theorem eventually_contMDiffAt_curve {f : B → ℂ} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) :
    ∀ᶠ z in 𝓝 b, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e b) :=
    (analyticAt_symm_curveChart_iff b hb).mpr hf
  have hn := (e.continuousAt hb).tendsto.eventually ha.eventually_analyticAt
  filter_upwards [hn, e.open_source.mem_nhds hb] with z hz hzs
  exact (analyticAt_symm_curveChart_iff b hzs).mp hz

theorem exists_holomorphic_factor_curve (t f : HolomorphicFunction ℂ B)
    (ht : ∀ z, t z = 0 → z = b)
    (h : curveOrderAt t b ≤ curveOrderAt f b) :
    ∃ g : HolomorphicFunction ℂ B, ∀ z, f z = g z * t z := by
  classical
  let : T1Space B := ChartedSpace.t1Space ℂ B
  obtain ⟨u, hu, hfu⟩ := (curveOrderAt_le_iff t.contMDiff.contMDiffAt f.contMDiff.contMDiffAt).mp h
  let g : B → ℂ := fun z ↦ if z = b then u b else f z / t z
  have hgu : g =ᶠ[𝓝 b] u := by
    filter_upwards [hfu] with z hz
    by_cases hzb : z = b
    · subst z
      simp [g]
    · have htz : t z ≠ 0 := fun hzero ↦ hzb (ht z hzero)
      simp [g, hzb, hz, htz]
  have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g := by
    intro z
    by_cases hzb : z = b
    · subst z
      exact hu.congr_of_eventuallyEq hgu
    · have htz : t z ≠ 0 := fun hzero ↦ hzb (ht z hzero)
      apply ((f.contMDiff z).div₀ (t.contMDiff z) htz).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hzb] with y hy
      simp [g, hy]
  refine ⟨⟨g, hg⟩, ?_⟩
  intro z
  by_cases hzb : z = b
  · subst z
    have he := hfu.self_of_nhds
    simpa [g] using he
  · have htz : t z ≠ 0 := fun hzero ↦ hzb (ht z hzero)
    simp [g, hzb, htz]

/-- A parameter with one simple zero divides exactly the functions vanishing there. -/
theorem dvd_of_simple_zero_curve (t f : HolomorphicFunction ℂ B)
    (ht : ∀ z, t z = 0 → z = b)
    (hs : curveOrderAt t b = 1) : t ∣ f ↔ f b = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    have hzero : t b = 0 := by
      by_contra ht0
      have ho := (curveOrderAt_eq_zero t.contMDiff.contMDiffAt).mpr ht0
      rw [hs] at ho
      exact one_ne_zero ho
    simp [hzero]
  · intro hf
    have hn : curveOrderAt f b ≠ 0 := by
      intro hz
      exact (curveOrderAt_eq_zero f.contMDiff.contMDiffAt).mp hz hf
    have hle : curveOrderAt t b ≤ curveOrderAt f b := by
      rw [hs]
      exact Order.one_le_iff_ne_zero.mpr hn
    obtain ⟨g, hg⟩ := exists_holomorphic_factor_curve t f ht hle
    refine ⟨g, ?_⟩
    ext z
    exact (hg z).trans (mul_comm _ _)

end ComplexGeometry
