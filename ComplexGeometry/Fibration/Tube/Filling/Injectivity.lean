module

import ComplexGeometry.Fibration.Tube.Filling.TubeMeridian
import ComplexGeometry.Topology.FiberBundle.Restriction.FillingInjection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Filling an irreducible fiber preserves injectivity from a nearby fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  {W : Opens B} (hw : ∀ y, y ∈ W ↔ y ∈ U ∧ y ≠ b.val) (a : W)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))

include hpr hs e hc hi in
omit [T2Space M] in
theorem injective_rationalHomology_inclusionInTube_of_puncturedDisc
    (h : Injective (RationalHomology.map (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1)) :
    Injective (RationalHomology.map
      (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) (U := U)
        ⟨a.val, ((hw a.val).mp a.property).1⟩) 1) := by
  let i : W ≤ U := fun y hy ↦ ((hw y).mp hy).1
  obtain ⟨u, _, hker, hne⟩ := exists_tubeMeridian_ker_of_irreducible hp hpr hs e b hw a hc hi
  apply injective_inclusionInTube_of_projection (⟨p, hp.continuous⟩ : C(M, B)) i a h
  exact ⟨IntegralHomology.toRational _ 1 u, hker, hne⟩

end ComplexGeometry
