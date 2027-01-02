module

import ComplexGeometry.Manifold.Function.RealHolomorphic
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Constancy of real affine changes on holomorphic slices

Two points where the reference function takes distinct values determine
a real affine transformation. Holomorphic dependence forces both coefficients to be
constant. The identity theorem on vertical balls supplies the two values
on the same nearby slices.
-/

public section

open Function Filter Metric Set TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {t : D}

theorem eventually_eq_of_analyticAt_real {u : D → ℂ} (hu : AnalyticAt ℂ u t)
    (hr : ∀ᶠ s in 𝓝 t, (u s).im = 0) : ∀ᶠ s in 𝓝 t, u s = u t := by
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp (hu.eventually_analyticAt.and hr)
  let V : Opens D := ⟨ball t r,isOpen_ball⟩
  have : PreconnectedSpace V :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball t r).isPreconnected
  have hd : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ) (u ∘ (Subtype.val : V → D)) := by
    intro s
    have h : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ u s.val :=
      contMDiffAt_iff_contDiffAt.mpr (hs s.property).1.contDiffAt
    exact (h.comp s contMDiff_subtypeVal.contMDiffAt).mdifferentiableAt (by simp)
  filter_upwards [ball_mem_nhds t hr'] with s h
  exact eq_of_real_holomorphic hd (fun y ↦ (hs y.property).2) ⟨s,h⟩ ⟨t,mem_ball_self hr'⟩

namespace RealUpperAffine

theorem eventually_constant_of_two_values {f g u v : D → ℂ} {a : D → RealUpperAffine}
    (hf : AnalyticAt ℂ f t) (hg : AnalyticAt ℂ g t) (hu : AnalyticAt ℂ u t)
    (hv : AnalyticAt ℂ v t) (hne : u t ≠ v t)
    (he : ∀ᶠ s in 𝓝 t, f s = (a s).act (u s) ∧ g s = (a s).act (v s)) :
    ∀ᶠ s in 𝓝 t, a s = a t := by
  have h₀ := sub_ne_zero.mpr hne
  have h₁ : AnalyticAt ℂ (fun s ↦ ((a s).a : ℂ)) t := by
    apply ((hf.sub hg).div (hu.sub hv) h₀).congr
    filter_upwards [he, (hu.sub hv).continuousAt.eventually_ne h₀] with s hs hn
    simp only [Pi.div_apply,Pi.sub_apply,hs.1,hs.2,act]
    exact (div_eq_iff hn).mpr (by simp only [Pi.sub_apply]; ring)
  have h₂ : AnalyticAt ℂ (fun s ↦ ((a s).b : ℂ)) t := by
    apply (hf.sub (h₁.mul hu)).congr
    filter_upwards [he] with s hs
    simp [hs.1,act]
  filter_upwards [eventually_eq_of_analyticAt_real h₁ (Eventually.of_forall fun _ ↦ rfl),
    eventually_eq_of_analyticAt_real h₂ (Eventually.of_forall fun _ ↦ rfl)] with s h h'
  exact RealUpperAffine.ext (Complex.ofReal_injective h) (Complex.ofReal_injective h')

/-- It suffices to compare germs at a single constant vertical coordinate
over each nearby parameter. No regularity of the transformation as a
function of the parameter is required. -/
theorem transition_of_slices {f g : F × D → ℂ} {x : F}
    (hf : AnalyticAt ℂ f (x,t)) (hg : AnalyticAt ℂ g (x,t))
    (hn : ¬ ∀ᶠ y in 𝓝 x, g (y,t) = g (x,t))
    (he : ∀ᶠ s in 𝓝 t, ∃ a : RealUpperAffine, ∀ᶠ y in 𝓝 x, f (y,s) = a.act (g (y,s))) :
    ∃ a : RealUpperAffine, ∀ᶠ z in 𝓝 (x,t), f z = a.act (g z) := by
  classical
  have ha := hf.eventually_analyticAt.and hg.eventually_analyticAt
  rw [eventually_iff,nhds_prod_eq] at ha
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp ha
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let W := ball x r
  have hx : x ∈ W := mem_ball_self hr
  have hs : ∀ᶠ s in 𝓝 t, ∃ a : RealUpperAffine, ∀ y ∈ W, f (y,s) = a.act (g (y,s)) := by
    filter_upwards [he,hV] with s he' hV'
    obtain ⟨a,ha⟩ := he'
    have hf' : AnalyticOnNhd ℂ (fun y ↦ f (y,s)) W :=
      fun y hy ↦ (hUV (mk_mem_prod (hsub hy) hV')).1.comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    have hg' : AnalyticOnNhd ℂ (fun y ↦ g (y,s)) W :=
      fun y hy ↦ (hUV (mk_mem_prod (hsub hy) hV')).2.comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    have hb : AnalyticOnNhd ℂ (fun y ↦ a.act (g (y,s))) W :=
      fun y hy ↦ (analyticAt_const.mul (hg' y hy)).add analyticAt_const
    exact ⟨a,fun _ hy ↦ hf'.eqOn_of_preconnected_of_eventuallyEq hb
      (convex_ball x r).isPreconnected hx ha hy⟩
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ W, g (y,t) ≠ g (x,t) := by
    by_contra! h
    exact hn ((isOpen_ball.eventually_mem hx).mono h)
  let P := {s | ∃ a : RealUpperAffine, ∀ y ∈ W, f (y,s) = a.act (g (y,s))}
  choose! a h using (show ∀ s ∈ P, ∃ a : RealUpperAffine, ∀ y ∈ W, f (y,s) = a.act (g (y,s))
    from fun _ hs' ↦ hs')
  have hv : t ∈ V := mem_of_mem_nhds hV
  have hh := hUV (mk_mem_prod (hsub hy) hv)
  have hc : ∀ᶠ s in 𝓝 t, a s = a t :=
    eventually_constant_of_two_values (f := fun s ↦ f (y,s)) (g := fun s ↦ f (x,s))
      (u := fun s ↦ g (y,s)) (v := fun s ↦ g (x,s))
      (hh.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (hh.2.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (hg.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) hne
      (hs.mono fun s h' ↦ ⟨h s h' y hy,h s h' x hx⟩)
  refine ⟨a t,?_⟩
  rw [nhds_prod_eq]
  filter_upwards [(isOpen_ball.eventually_mem hx).prod_mk (hs.and hc)] with ⟨w,s⟩ hw
  rw [← show a s = a t from hw.2.2]
  exact h s hw.2.1 w hw.1

end RealUpperAffine

end ComplexGeometry
