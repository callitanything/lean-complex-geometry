module

import ComplexGeometry.Manifold.Extension.BoundedCodiscrete
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Constancy of bounded holomorphic functions outside a closed discrete set
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [PreconnectedSpace B]

theorem eq_of_bounded_on_codiscrete_curve {f : B → ℂ} {U : Set B} {C : ℝ}
    (ho : IsOpen U) (hu : U ∈ codiscrete B)
    (hd : ∀ b ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f b) (hb : ∀ b ∈ U, ‖f b‖ ≤ C)
    {a b : B} (ha : a ∈ U) (hb' : b ∈ U) : f a = f b := by
  obtain ⟨g, hg, he⟩ := exists_mdifferentiable_extension_of_bounded ho hu hd hb
  exact (he ha).symm.trans ((hg.apply_eq_of_compactSpace a b).trans (he hb'))

end ComplexGeometry
