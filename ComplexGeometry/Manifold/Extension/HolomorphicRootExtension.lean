module

import ComplexGeometry.AnalyticSet.Extremum.BoundedHypersurface
import ComplexGeometry.Manifold.Extension.RootRegularity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Extension of a continuous root through the zero set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]


/-- A bounded continuous root on the complement of the zero set extends
uniquely. No regularity of the zero set is required. -/
theorem existsUnique_extension_of_continuous_root {g : X → ℂ}
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g) {U : Opens X}
    (hd : Dense (U : Set X)) (hU : ∀ x, x ∈ U ↔ g x ≠ 0)
    {n : ℕ} (hn : 0 < n) {r : U → ℂ} (hr : Continuous r)
    {C : ℝ} (hb : ∀ x, ‖r x‖ ≤ C) (he : ∀ x : U, r x ^ n = g x.val) :
    ∃! F : X → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧
      (∀ x : U, F x.val = r x) ∧ ∀ x, F x ^ n = g x := by
  classical
  let f : X → ℂ := Function.extend (Subtype.val : U → X) r (fun _ ↦ 0)
  have hfx (x : U) : f x.val = r x := Subtype.val_injective.extend_apply _ _ x
  have hf (x : X) (hx : g x ≠ 0) :
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧ ‖f x‖ ≤ C := by
    let y : U := ⟨x,(hU x).mpr hx⟩
    have hne : r y ≠ 0 := fun h ↦ hx ((he y).symm.trans (by rw [h,zero_pow hn.ne']))
    have hrn : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun t ↦ r t ^ n) := by
      rw [show (fun t ↦ r t ^ n) = g ∘ Subtype.val from funext he]
      exact hg.comp contMDiff_subtypeVal
    refine ⟨(contMDiffAt_subtype_iff (f := f) (x := y)).mp ?_,?_⟩
    · exact (contMDiffAt_of_pow hn (hr.continuousAt (x := y)) hne (hrn y)).congr_of_eventuallyEq
        (Eventually.of_forall hfx)
    · change ‖f y.val‖ ≤ C
      rw [hfx]
      exact hb y
  have hd' : Dense {x | g x ≠ 0} := hd.mono fun x ↦ (hU x).mp
  obtain ⟨F,⟨hF,hf'⟩,_⟩ := existsUnique_extension_of_bounded_dense hg hd' hf
  have H (x : U) : F x.val = r x := (hf' _ ((hU _).mp x.property)).trans (hfx x)
  refine ⟨F,⟨hF,H,?_⟩,?_⟩
  · have hh : (fun x ↦ F x ^ n) = g := by
      apply Continuous.ext_on hd (hF.continuous.pow n) hg.continuous
      intro x hx
      exact (congrArg (fun z ↦ z ^ n) (H ⟨x,hx⟩)).trans (he ⟨x,hx⟩)
    exact congrFun hh
  · intro G hG
    exact Continuous.ext_on hd hG.1.continuous hF.continuous fun x hx ↦
      (hG.2.1 ⟨x,hx⟩).trans (H ⟨x,hx⟩).symm

end ComplexGeometry
