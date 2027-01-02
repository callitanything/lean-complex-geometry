module

import ComplexGeometry.Curve.Removable.BoundedPuncture
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Bounded holomorphic functions off a closed discrete set on a curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

theorem exists_mdifferentiable_extension_of_bounded {f : B → ℂ} {U : Set B} {C : ℝ}
    (ho : IsOpen U) (hu : U ∈ codiscrete B)
    (hd : ∀ b ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f b) (hb : ∀ b ∈ U, ‖f b‖ ≤ C) :
    ∃ g : B → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ EqOn g f U := by
  classical
  have hnear (b : B) : ∀ᶠ a in 𝓝[≠] b, a ∈ U :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp hu b
  have hex (b : B) : ∃ z : ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (update f b z) b := by
    apply exists_mdifferentiableAt_update_of_bounded
    filter_upwards [hnear b] with a ha
    exact ⟨hd a ha, hb a ha⟩
  choose w hw using hex
  let g : B → ℂ := fun a ↦ if a ∈ U then f a else w a
  refine ⟨g, ?_, ?_⟩
  · intro b
    by_cases hbu : b ∈ U
    · apply (hd b hbu).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hbu] with a ha
      simp [g, ha]
    · apply (hw b).congr_of_eventuallyEq
      have hn : ∀ᶠ a in 𝓝 b, a ≠ b → a ∈ U := eventually_nhdsWithin_iff.mp (hnear b)
      filter_upwards [hn] with a ha
      by_cases hab : a = b
      · subst a
        simp [g, hbu]
      · have hau := ha hab
        simp [g, hau, hab]
  · intro b hb'
    simp [g, hb']

end ComplexGeometry
