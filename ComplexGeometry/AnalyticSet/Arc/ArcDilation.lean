module

public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Curve.Map.CurveRamification
public import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc

/-!
# Representing transverse germs by unit disks

A holomorphic arc germ can be restricted and rescaled so its entire
punctured disk lies in a prescribed open subset. A nonzero dilation
preserves every vanishing order, including infinite order.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {d : ℂ → M}

theorem ramificationIndexAt_mul {r : ℂ} (hr : r ≠ 0) :
    ramificationIndexAt (fun z : ℂ ↦ r * z) 0 = 1 := by
  apply ramificationIndexAt_eq_one_of_leftInverse
    (q := fun z : ℂ ↦ r⁻¹ * z)
  · exact (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
  · exact (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
  · filter_upwards with z
    simp [hr]

theorem LineCocycle.orderAlong_dilation {L : LineCocycle E M ι} (t : L.sections)
    (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0) {r : ℂ} (hr : r ≠ 0) :
    L.orderAlong t (fun z ↦ d (r * z)) = L.orderAlong t d := by
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℂ ↦ r * z) 0 :=
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
  have hg := ((L.mem_sections_iff_at_index.mp t.property) (d 0)).comp 0 hd
  have h := curveOrderAt_comp (p := fun z : ℂ ↦ r * z) (b := (0 : ℂ)) (by simpa using hg) hp
  simpa [LineCocycle.orderAlong, Function.comp_def, ramificationIndexAt_mul hr] using h

variable [CompleteSpace E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem eventually_contMDiffAt_arc {x : ℂ}
    (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d x) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d z := by
  let e := chartAt E (d x)
  have hs : d x ∈ e.source := mem_chart_source E (d x)
  have ht : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e (d x) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (d x)) hs
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ (e ∘ d) x := ht.comp x hd
  have hdiff : ContDiffAt ℂ 1 (e ∘ d) x := hc.contDiffAt.of_le (by simp)
  obtain ⟨W, hW, hdiff⟩ := hdiff.contDiffOn le_rfl (by simp)
  have ha : AnalyticAt ℂ (e ∘ d) x :=
    (hdiff.differentiableOn (by simp)).analyticAt hW
  have he : (e.symm ∘ e ∘ d) =ᶠ[𝓝 x] d := by
    filter_upwards [hd.continuousAt.eventually (e.open_source.mem_nhds hs)] with y hy
    simp only [Function.comp_apply, e.left_inv hy]
  filter_upwards [ha.eventually_analyticAt, hd.continuousAt.eventually (e.open_source.mem_nhds hs),
    eventually_eventuallyEq_nhds.mpr he] with z hz hzs hez
  have ht' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm (e (d z)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (d x)) (e.map_source hzs)
  have hh := ht'.comp z hz.contDiffAt.contMDiffAt
  exact hh.congr_of_eventuallyEq hez.symm

theorem exists_filling_disk_of_arc {V : Opens M}
    (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0) (hv : ∀ᶠ z in 𝓝[≠] 0, d z ∈ V) :
    ∃ r : ℂ, r ≠ 0 ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ (fun z ↦ d (r * z)) (ball 0 1) ∧
      ∃ j : C(UpperDisc.disc, V), ∀ z, (j z).val = d (r * z.val) := by
  have hv' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → d z ∈ V :=
    eventually_nhdsWithin_iff.mp hv
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hv'.and (eventually_contMDiffAt_arc hd))
  let r : ℂ := (ε / 2 : ℝ)
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (ne_of_gt (half_pos hε))
  have hmem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : r * z ∈ ball (0 : ℂ) ε := by
    rw [mem_ball, dist_zero_right] at hz ⊢
    have hnorm : ‖r‖ = ε / 2 := by simp [r, le_of_lt hε]
    rw [norm_mul, hnorm]
    nlinarith [norm_nonneg z]
  have hs (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (r * z) :=
    (hball (hmem z hz)).2
  have hh : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ (fun z ↦ d (r * z)) (ball 0 1) := by
    intro z hz
    exact ((hs z hz).comp z ((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt)).contMDiffWithinAt
  refine ⟨r, hr, hh, ?_⟩
  have hval (z : UpperDisc.disc) : d (r * z.val) ∈ V := by
    have hz : z.val ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]
      exact z.property.2
    exact (hball (hmem z.val hz)).1 (mul_ne_zero hr z.property.1)
  refine ⟨⟨fun z ↦ ⟨d (r * z.val), hval z⟩, ?_⟩, fun z ↦ rfl⟩
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : z.val ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]
    exact z.property.2
  exact (hs z.val hz).continuousAt.comp (f := fun w : UpperDisc.disc ↦ r * w.val)
    (show ContinuousAt (fun w : UpperDisc.disc ↦ r * w.val) z by fun_prop)

end ComplexGeometry
