module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Prescribing a germ of a continuous map with fixed values on a subset
-/

public section

open Filter Set Function Metric
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace Y]

/-- Interpolate in a target chart. The replacement only needs to be
continuous near the point and to agree with the fixed values there. -/
theorem exists_continuous_eqOn_of_germ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] (f : C(X, Y)) {g : X → Y} {S : Set X} {x : X} (hx : x ∈ S)
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt g z)
    (he : ∀ᶠ z in 𝓝 x, z ∈ S → g z = f z) :
    ∃ F : C(X, Y), EqOn F f S ∧ F =ᶠ[𝓝 x] g := by
  classical
  let e := chartAt E (f x)
  have hx' : f x ∈ e.source := mem_chart_source E _
  have hg : g x = f x := he.self_of_nhds hx
  obtain ⟨δ,hδ,hball⟩ := isOpen_iff.mp e.open_target _ (e.map_source hx')
  let V := ball (e (f x)) δ
  have hV : e.source ∩ e ⁻¹' V ∈ 𝓝 (f x) :=
    inter_mem (e.open_source.mem_nhds hx')
      ((e.continuousAt hx') (ball_mem_nhds _ hδ))
  have hfv : ∀ᶠ z in 𝓝 x, f z ∈ e.source ∩ e ⁻¹' V := f.continuous.continuousAt hV
  have hgv : ∀ᶠ z in 𝓝 x, g z ∈ e.source ∩ e ⁻¹' V :=
    hc.self_of_nhds (show e.source ∩ e ⁻¹' V ∈ 𝓝 (g x) by rwa [hg])
  obtain ⟨D,hD,hDo,hxD⟩ := mem_nhds_iff.mp (hc.and (he.and (hfv.and hgv)))
  obtain ⟨W,hWo,hxW,hWD,hWc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hDo (singleton_subset_iff.mpr hxD)
  obtain ⟨w,hw,-,hwD,hwI⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hWc hDo hWD
  let u : X → E := fun z ↦ (1 - w z) • e (f z) + w z • e (g z)
  have hu (z : X) (hz : z ∈ D) : u z ∈ e.target := by
    obtain ⟨-, -, ⟨-,h₁⟩, -, h₂⟩ := hD hz
    exact hball ((convex_ball _ δ) h₁ h₂ (sub_nonneg.mpr (hwI z).2) (hwI z).1
      (sub_add_cancel _ _))
  let F := fun z : X ↦ if z ∈ D then e.symm (u z) else f z
  have hz0 (z : X) (hz : z ∉ tsupport w) : F z = f z := by
    by_cases hd : z ∈ D
    · simp [F, hd, u, image_eq_zero_of_notMem_tsupport hz, e.left_inv (hD hd).2.2.1.1]
    · simp [F, hd]
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    by_cases hd : z ∈ D
    · have hcf := (e.continuousAt (hD hd).2.2.1.1).comp f.continuous.continuousAt
      have hcg := (e.continuousAt (hD hd).2.2.2.1).comp (hD hd).1
      have hcu : ContinuousAt u z :=
        ((continuousAt_const.sub w.continuous.continuousAt).smul hcf).add
          (w.continuous.continuousAt.smul hcg)
      apply ((e.symm.continuousAt (hu z hd)).comp hcu).congr
      filter_upwards [hDo.mem_nhds hd] with a ha
      simp [F, ha]
    · apply f.continuous.continuousAt.congr
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds (mt (@hwD z) hd)] with a ha
      exact (hz0 a ha).symm
  refine ⟨⟨F,hF⟩, fun z hz ↦ ?_, ?_⟩
  · change F z = _
    by_cases hd : z ∈ D
    · rw [show F z = e.symm (u z) by simp [F, hd]]
      simp only [u, (hD hd).2.1 hz, ← add_smul, sub_add_cancel, one_smul, e.left_inv (hD hd).2.2.1.1]
    · simp [F, hd]
  · filter_upwards [hWo.mem_nhds (singleton_subset_iff.mp hxW)] with z hz
    have hd := hWD (subset_closure hz)
    have hwz : w z = 1 := hw (subset_closure hz)
    change F z = _
    simp [F, hd, u, hwz, e.left_inv (hD hd).2.2.2.1]

end ComplexGeometry
