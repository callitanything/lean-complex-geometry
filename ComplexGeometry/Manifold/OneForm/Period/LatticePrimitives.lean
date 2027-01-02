module

public import ComplexGeometry.Torus.TranslationProjection
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Holomorphic primitives with lattice differences
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

/-- Local primitives of a family of holomorphic one-forms in preferred
cotangent coordinates. The prescribed lattice contains all differences. -/
structure LatticePrimitives (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    {J : Type} (L : Submodule ℤ (J → ℂ)) where
  domain : X → Opens X
  center : ∀ i, i ∈ domain i
  lift : X → X → J → ℂ
  forms : J → holomorphicOneForms E X
  holomorphic : ∀ i j x, x ∈ domain i →
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ lift i y j) x
  periods : ∀ i k x, x ∈ domain i → x ∈ domain k → lift k x - lift i x ∈ L
  differential : ∀ i j x, x ∈ domain i →
    (forms j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ lift i y j) x

namespace LatticePrimitives

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)

variable [Fintype J]

/-- The map to the translation quotient given by the primitives. -/
def periodMap (x : X) : AddAction.orbitRel.Quotient L (J → ℂ) :=
  translationProjection L (D.lift x x)

theorem periodMap_eq {x i : X} (hi : x ∈ D.domain i) :
    D.periodMap x = translationProjection L (D.lift i x) :=
  (translationProjection_eq_iff L).mpr (D.periods _ _ _ hi (D.center x))

omit [Fintype J] in
theorem continuousAt_lift {x i : X} (hi : x ∈ D.domain i) : ContinuousAt (D.lift i) x :=
  continuousAt_pi.mpr fun j ↦ (D.holomorphic i j x hi).continuousAt

variable [DiscreteTopology L]

theorem continuous_periodMap : Continuous D.periodMap := by
  rw [continuous_iff_continuousAt]
  intro x
  apply ((isCoveringMap_translationProjection L).continuous.continuousAt.comp
    (D.continuousAt_lift (D.center x))).congr_of_eventuallyEq
  filter_upwards [(D.domain x).isOpen.mem_nhds (D.center x)] with y hy
  exact D.periodMap_eq hy

end LatticePrimitives

end ComplexGeometry
