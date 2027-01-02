module

import ComplexGeometry.Curve.Removable.BoundedPuncture
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Curve.Removable.Countable

/-!
# Filling bounded isolated singularities by punctured limits on a curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

variable {f : B → ℂ} {b : B}

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem punctured_limit_of_continuousAt (h : ContinuousAt f b) :
    limUnder (𝓝[≠] b) f = f b := by
  let := nhdsNE_neBot_curve b
  exact (h.tendsto.mono_left (nhdsWithin_le_nhds (s := {b}ᶜ))).limUnder_eq

theorem contMDiffAt_punctured_limits {C : ℝ}
    (h : ∀ᶠ c in 𝓝[≠] b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f c ∧ ‖f c‖ ≤ C) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun c ↦ limUnder (𝓝[≠] c) f) b := by
  classical
  let : T1Space B := ChartedSpace.t1Space ℂ B
  obtain ⟨w,hw⟩ := exists_mdifferentiableAt_update_of_bounded h
  let g := update f b w
  have h' : ∀ᶠ c in 𝓝 b, c ≠ b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f c :=
    eventually_nhdsWithin_iff.mp (h.mono fun _ hc ↦ hc.1)
  have he : ∀ᶠ c in 𝓝 b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g c ∧ limUnder (𝓝[≠] c) f = g c := by
    filter_upwards [h'] with c hc
    by_cases he : c = b
    · subst c
      let := nhdsNE_neBot_curve b
      have ht : Tendsto f (𝓝[≠] b) (𝓝 (g b)) := by
        apply (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [self_mem_nhdsWithin] with a ha
        exact update_of_ne (show a ≠ b from ha) _ _
      exact ⟨hw,ht.limUnder_eq⟩
    · refine ⟨(hc he).congr_of_eventuallyEq ?_,?_⟩
      · filter_upwards [isOpen_ne.eventually_mem he] with y hy
        exact update_of_ne hy _ _
      · exact (punctured_limit_of_continuousAt (hc he).continuousAt).trans (update_of_ne he _ _).symm
  obtain ⟨U,hU,ho,hb⟩ := mem_nhds_iff.mp he
  have hd : ∀ c ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g c := fun _ hc ↦ (hU hc).1
  have hg := contMDiffOn_curve_of_countable_exception ho
    (fun c hc ↦ (hd c hc).continuousAt.continuousWithinAt)
    countable_empty (fun c hc _ ↦ hd c hc)
  exact ((hg b hb).contMDiffAt (ho.mem_nhds hb)).congr_of_eventuallyEq (he.mono fun _ h ↦ h.2)

end ComplexGeometry
