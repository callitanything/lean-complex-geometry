module

import ComplexGeometry.AnalyticSet.Arc.ArcCoordinates
import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianBoxChart
public import ComplexGeometry.AnalyticSet.Meridian.Local.LocalMeridian
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Constructing a local meridian with transverse order one

The first coordinate in a product box is the actual local equation.
Its central slice has order one and detects the local periods of every
character with values in a small abelian group.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {x : M} {g : M → ℂ} {c : ℂ → M}

theorem exists_localMeridian_of_transverse_arc {V : Opens M}
    (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x)
    (hv : ∀ᶠ y in 𝓝 x, y ∈ V ↔ g y ≠ 0)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) (hx : c 0 = x)
    (h : analyticOrderAt (g ∘ c) 0 = 1) :
    ∃ d : ℂ → M, d 0 = x ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) ∧
      analyticOrderAt (g ∘ d) 0 = 1 ∧
      ∃ j : C(UpperDisc.disc, V), (∀ z, (j z).val = d z.val) ∧
        IsLocalMeridian V x (UpperDisc.meridian j) := by
  obtain ⟨P, e, hxs, hx0, heq, hreg⟩ := exists_chart_of_transverse_arc hg hc hx h
  have hv' : ∀ᶠ y in 𝓝 x, y ∈ V ↔ (e y).1 ≠ 0 := by
    filter_upwards [hv, heq] with y hy he
    simpa only [he] using hy
  let W : Set (ℂ × P) := {q | ContMDiffAt 𝓘(ℂ, ℂ × P) 𝓘(ℂ, E) ∞ e.symm q}
  obtain ⟨r, hr, A, hball, hxA, hslice⟩ := exists_meridianBox_of_chart e hxs hx0 hv' hreg
  let b : ball (e x).2 r := ⟨(e x).2, mem_ball_self hr⟩
  let k : ℂ → ℂ × P := fun z ↦ ((r : ℂ) * z, (e x).2)
  let d : ℂ → M := e.symm ∘ k
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hkb (z : ℂ) (hz : z ∈ ball 0 1) : k z ∈ ball (e x) r := by
    rw [← ball_prod_same]
    constructor
    · change (r : ℂ) * z ∈ ball (e x).1 r
      rw [hx0, mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      have hz' : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
      nlinarith
    · exact mem_ball_self hr
  have hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × P) ∞ k := by
    exact ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contMDiff
  have hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) := by
    intro z hz
    exact (((hball (hkb z hz)).2).comp z hk.contMDiffAt).contMDiffWithinAt
  have hd0 : d 0 = x := by
    change e.symm ((r : ℂ) * 0, (e x).2) = x
    have hh : ((r : ℂ) * 0, (e x).2) = e x := by
      apply Prod.ext
      · simpa only [mul_zero] using hx0.symm
      · rfl
    rw [hh, e.left_inv hxs]
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), g (d z) = (r : ℂ) * z := by
    have ht := hd.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hdnear : ∀ᶠ z in 𝓝 (0 : ℂ), (e (d z)).1 = g (d z) := by
      have htend : Tendsto d (𝓝 0) (𝓝 x) := by simpa only [hd0] using ht.continuousAt.tendsto
      exact htend.eventually heq
    have hbnear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    filter_upwards [hdnear, hbnear] with z hz hzB
    rw [← hz]
    change (e (e.symm (k z))).1 = _
    rw [e.right_inv ((hball (hkb z hzB)).1)]
  have horder : analyticOrderAt (g ∘ d) 0 = 1 := by
    change analyticOrderAt (fun z ↦ g (d z)) 0 = 1
    rw [analyticOrderAt_congr hnear]
    change analyticOrderAt ((fun _ : ℂ ↦ (r : ℂ)) * id) 0 = 1
    simpa [hrC] using (analyticOrderAt_const_mul (f := id) (z₀ := (0 : ℂ)) analyticAt_id (r : ℂ))
  let : ContractibleSpace (ball (e x).2 r) :=
    (convex_ball _ _).contractibleSpace ⟨(e x).2, mem_ball_self hr⟩
  refine ⟨d, hd0, hd, horder, A.slice b, ?_, A.isLocalMeridian hxA b⟩
  intro z
  exact hslice z

end ComplexGeometry
