module

public import ComplexGeometry.Analysis.Gluing.Charts.ParametricCharts
import Mathlib.Tactic.Positivity.Finset

/-!
# Scaling on a finite system of compact patches

Use one scalar on all patches. Its absolute value is determined by
the largest value on their compact sets, including their boundaries.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ComplexGeometry.ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Finite ι] (P : ParametricCharts ι F)

/-- One scalar bound works on all the compact sets. -/
def BoundedBy (f : ι → F → ℂ) (C : ℝ) : Prop :=
  ∀ i, ∀ x ∈ P.K i, ‖f i x‖ ≤ C

/-- At least one point attains the bound one. -/
def Normalized (f : ι → F → ℂ) : Prop :=
  P.BoundedBy f 1 ∧ ∃ i, ∃ x ∈ P.K i, ‖f i x‖ = 1

theorem exists_normalized {f : ι → F → ℂ}
    (hc : ∀ i, ContinuousOn (f i) (P.K i))
    (hn : ∃ i, ∃ x ∈ P.K i, f i x ≠ 0) :
    ∃ c : ℂ, P.Normalized (fun i x ↦ c * f i x) := by
  classical
  let S : Set ℝ := ⋃ i, (fun x ↦ ‖f i x‖) '' (P.K i)
  have hcompact : IsCompact S := by
    apply isCompact_iUnion
    intro i
    exact (P.compact i).image_of_continuousOn (hc i).norm
  obtain ⟨i₀, x₀, hx₀, hn₀⟩ := hn
  have hs : S.Nonempty := ⟨‖f i₀ x₀‖, mem_iUnion.mpr ⟨i₀, x₀, hx₀, rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := hcompact.exists_isGreatest hs
  obtain ⟨j, y, hy, hym⟩ := mem_iUnion.mp hm
  have hmpos : 0 < m := lt_of_lt_of_le (norm_pos_iff.mpr hn₀) (hmax (mem_iUnion.mpr ⟨i₀, x₀, hx₀, rfl⟩))
  refine ⟨(m : ℂ)⁻¹, ?_, ?_⟩
  · intro i x hx
    have hle : ‖f i x‖ ≤ m := hmax (mem_iUnion.mpr ⟨i, x, hx, rfl⟩)
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmpos]
    exact (inv_mul_le_one₀ hmpos).mpr hle
  · refine ⟨j, y, hy, ?_⟩
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmpos]
    change ‖f j y‖ = m at hym
    rw [hym]
    exact inv_mul_cancel₀ hmpos.ne'

theorem exists_normalized_of_unbounded {l : Ultrafilter ℂ} {f : ℂ → ι → F → ℂ}
    (hc : ∀ᶠ s in (l : Filter ℂ), ∀ i, ContinuousOn (f s i) (P.K i))
    (hn : ¬ ∃ C : ℝ, ∀ᶠ s in (l : Filter ℂ), P.BoundedBy (f s) C) :
    ∃ c : ℂ → ℂ, Tendsto c l (𝓝 0) ∧
      ∀ᶠ s in (l : Filter ℂ), P.Normalized (fun i x ↦ c s * f s i x) := by
  classical
  have hunbounded (D : ℝ) : ∀ᶠ s in (l : Filter ℂ), ¬ P.BoundedBy (f s) D :=
    Ultrafilter.eventually_not.mpr (fun hD ↦ hn ⟨D, hD⟩)
  have hnonzero : ∀ᶠ s in (l : Filter ℂ), ∃ i, ∃ x ∈ P.K i, f s i x ≠ 0 := by
    filter_upwards [hunbounded 0] with s hs
    by_contra hzero
    apply hs
    intro i x hx
    have hz : f s i x = 0 := by
      by_contra hne
      exact hzero ⟨i, x, hx, hne⟩
    simp [hz]
  have hex : ∀ᶠ s in (l : Filter ℂ), ∃ c : ℂ,
      P.Normalized (fun i x ↦ c * f s i x) := by
    filter_upwards [hc, hnonzero] with s hcs hns
    exact P.exists_normalized hcs hns
  let c : ℂ → ℂ := fun s ↦ if h : ∃ z : ℂ, P.Normalized (fun i x ↦ z * f s i x)
    then Classical.choose h else 0
  have hnorm : ∀ᶠ s in (l : Filter ℂ), P.Normalized (fun i x ↦ c s * f s i x) := by
    filter_upwards [hex] with s hs
    exact (by simpa [c, hs] using Classical.choose_spec hs)
  refine ⟨c, ?_, hnorm⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D : ℝ := 2 / ε
  have hD : 0 < D := by dsimp [D]; positivity
  have hDε : ε * D = 2 := by dsimp [D]; field_simp
  filter_upwards [hnorm, hunbounded D] with s hs hu
  have hv : ∃ i, ∃ x ∈ P.K i, D < ‖f s i x‖ := by
    by_contra hh
    apply hu
    intro i x hx
    exact le_of_not_gt (fun hgt ↦ hh ⟨i, x, hx, hgt⟩)
  obtain ⟨i, x, hx, hlarge⟩ := hv
  have hprod := hs.1 i x hx
  change ‖c s * f s i x‖ ≤ 1 at hprod
  rw [norm_mul] at hprod
  have hc0 : 0 ≤ ‖c s‖ := norm_nonneg _
  have hcsmall : ‖c s‖ < ε := by nlinarith
  simpa [dist_zero_right] using hcsmall

end ComplexGeometry.ParametricCharts
