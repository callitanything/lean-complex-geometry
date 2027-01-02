module

import ComplexGeometry.Analysis.Gluing.Charts.ChartEquations
public import ComplexGeometry.Analysis.Gluing.Charts.ChartLimit
public import ComplexGeometry.Analysis.Gluing.Charts.ChartNormalization
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic.Positivity.Finset

/-!
# Estimates from injective evaluation

Normalize by the maximum over all compact sets. If the limiting
homogeneous solution vanishes on the interiors, a point attaining
the maximum has a limit on a compact set. Even on the boundary,
a transition into an interior then contradicts normalization.
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry.ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {P : ParametricCharts ι F}
  {t : ℂ} {l : Ultrafilter ℂ} {f : ℂ → ι → F → ℂ} {d : ι → ι → F → ℂ}
  [Finite ι] {k : ι} {a : F}

theorem not_normalized_of_zero_limit {g : ι → F → ℂ}
    (h : P.Approximates l t f 0) (hl : (l : Filter ℂ) ≤ 𝓝 t)
    (hcover : P.Covers t) (hc : P.Converges l f g)
    (hz : ∀ i, ∀ x ∈ interior (P.K i), g i x = 0)
    (hn : ∀ᶠ s in (l : Filter ℂ), P.Normalized (f s)) : False := by
  classical
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp (hn.mono fun _ hs ↦ hs.2)
  obtain ⟨S, hS, he⟩ := eventually_iff_exists_mem.mp hi
  choose! y hy hy' using he
  have hm : ∀ᶠ s in (l : Filter ℂ), y s ∈ P.K i := by
    filter_upwards [hS] with s hs
    exact hy s hs
  obtain ⟨x, hx, ht⟩ := (P.compact i).ultrafilter_le_nhds (l.map y)
    (le_principal_iff.mpr hm)
  obtain ⟨j, ho⟩ := hcover i x hx
  have hz' := (h.tendsto_zero_on_overlap hl hc hz hx ho (y := y) ht hm).norm
  rw [norm_zero] at hz'
  have hu : Tendsto (fun s ↦ ‖f s i (y s)‖) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hS] with s hs
    exact (hy' s hs).symm
  exact zero_ne_one (tendsto_nhds_unique hz' hu)

variable [FiniteDimensional ℂ F]

/-- Normalized families with vanishing limiting error cannot have
evaluation tending to zero if it separates the central solutions. -/
theorem Separates.not_tendsto_zero (he : P.Separates t k a) (ha : a ∈ interior (P.K k))
    (hl : (l : Filter ℂ) ≤ 𝓝 t) (hcover : P.Covers t)
    (h : P.Approximates l t f 0) (hn : ∀ᶠ s in (l : Filter ℂ), P.Normalized (f s)) :
    ¬ Tendsto (fun s ↦ f s k a) l (𝓝 0) := by
  intro hz
  obtain ⟨g, hg, hc⟩ := h.exists_limit hl (C := 1) (hn.mono fun _ hs ↦ hs.1)
  have heq := tendsto_nhds_unique (hc.point ha) hz
  exact not_normalized_of_zero_limit h hl hcover hc (he _ hg heq) hn

/-- Approximate solutions whose values at the chosen point are zero
stay bounded, even for a nonzero limiting inhomogeneous term. -/
theorem Separates.bounded_of_zero (he : P.Separates t k a) (ha : a ∈ interior (P.K k))
    (hl : (l : Filter ℂ) ≤ 𝓝 t) (hcover : P.Covers t)
    (h : P.Approximates l t f d) (hz : ∀ᶠ s in (l : Filter ℂ), f s k a = 0) :
    ∃ C : ℝ, ∀ᶠ s in (l : Filter ℂ), P.BoundedBy (f s) C := by
  by_contra hn
  obtain ⟨c, hc, hnorm⟩ := P.exists_normalized_of_unbounded
    (h.1.mono fun _ hs i ↦ (hs i).continuousOn) hn
  apply he.not_tendsto_zero ha hl hcover (h.mul_zero hc) hnorm
  apply tendsto_const_nhds.congr'
  filter_upwards [hz] with s hs
  rw [hs, mul_zero]

/-- After shrinking, a section exists with a fixed normalization.
Positive dimension is needed on the nearby fibers, while injectivity of
evaluation here is required only for the central equations. -/
theorem Separates.eventually_exists_sectionAt (he : P.Separates t k a)
    (ha : a ∈ interior (P.K k)) (hcover : P.Covers t)
    (h : ∀ᶠ s in 𝓝 t, ∃ f, P.SectionAt s f ∧ ∃ i, ∃ x ∈ P.K i, f i x ≠ 0) :
    ∀ᶠ s in 𝓝 t, ∃ f, P.SectionAt s f ∧ f k a = 1 := by
  classical
  by_contra hn
  have hfreq : ∃ᶠ s in 𝓝 t, ¬ ∃ f, P.SectionAt s f ∧ f k a = 1 :=
    not_eventually.mp hn
  let U := {s | ¬ ∃ f, P.SectionAt s f ∧ f k a = 1}
  have hne : (𝓝 t ⊓ 𝓟 U).NeBot := frequently_iff_neBot.mp hfreq
  let l := Ultrafilter.of (𝓝 t ⊓ 𝓟 U)
  have hl' : (l : Filter ℂ) ≤ 𝓝 t ⊓ 𝓟 U := Ultrafilter.of_le _
  have hl := hl'.trans inf_le_left
  have hu := le_principal_iff.mp (hl'.trans inf_le_right)
  have hlocal : ∀ᶠ s in (l : Filter ℂ),
      ∃ f, P.SectionAt s f ∧ P.Normalized f ∧ f k a = 0 := by
    filter_upwards [h.filter_mono hl, hu] with s hs hno
    obtain ⟨f, hf, hn⟩ := hs
    obtain ⟨c, hc⟩ := P.exists_normalized (fun i ↦ (hf.1 i).continuousOn) hn
    refine ⟨_, hf.mul c, hc, ?_⟩
    have hz : f k a = 0 := by
      by_contra hne
      exact hno ⟨_, hf.mul (f k a)⁻¹, inv_mul_cancel₀ hne⟩
    exact mul_eq_zero_of_right c hz
  obtain ⟨S, hS, hq⟩ := eventually_iff_exists_mem.mp hlocal
  choose! u hsec hnorm hzero using hq
  have hr : ∀ᶠ s in (l : Filter ℂ), P.SectionAt s (u s) := by
    filter_upwards [hS] with s hs
    exact hsec s hs
  apply he.not_tendsto_zero ha hl hcover (approximates_of_sectionAt hl hr)
  · filter_upwards [hS] with s hs
    exact hnorm s hs
  · apply tendsto_const_nhds.congr'
    filter_upwards [hS] with s hs
    exact (hzero s hs).symm

end ComplexGeometry.ParametricCharts
