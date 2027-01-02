module

import ComplexGeometry.Fibration.BaseChange.Root.LocalRootLift
import ComplexGeometry.Manifold.Covering.Lift.DenseUniqueLift
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter

/-!
# Unique holomorphic lifts to the root cover for maps meeting the punctured locus densely
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} {N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  {g : N → M} {z : N → ℂ} (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ g)
  (hz : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ) ∞ z)
  (he : ∀ y, z y ^ D.multiplicity = f (g y))

include hg hz he

theorem existsUnique_lift (hd : Dense {y | z y ≠ 0}) :
    ∃! v : N → D.Cover, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ v ∧
      D.projection ∘ v = g ∧ D.parameter ∘ v = z := by
  let R : N → D.Cover → Prop := fun y r ↦ D.projection r = g y ∧ D.parameter r = z y
  have hu : ∀ y ∈ {y | z y ≠ 0}, ∀ a b, R y a → R y b → a = b := by
    intro y hy a b ha hb
    obtain ⟨r, hr, huniq⟩ := D.existsUnique_over_ne_zero (g y) (z y) hy (he y)
    exact (huniq a ha).trans (huniq b hb).symm
  have hl : ∀ x, ∃ v : N → D.Cover, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ v y ∧ R y (v y) := by
    intro x
    exact D.exists_localLift hg hz he x
  obtain ⟨v, ⟨hv, hR⟩, hun⟩ := existsUnique_contMDiff_of_dense_unique hd hu hl
  refine ⟨v, ⟨hv, funext (fun y ↦ (hR y).1), funext (fun y ↦ (hR y).2)⟩, ?_⟩
  intro w hw
  apply hun w
  refine ⟨hw.1, ?_⟩
  intro y
  exact ⟨congrFun hw.2.1 y, congrFun hw.2.2 y⟩

end RootPresentation

end ComplexGeometry
