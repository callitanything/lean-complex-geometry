module

import ComplexGeometry.Fibration.RegularFiber.RegularFiberSurjection
import ComplexGeometry.Topology.Map.Connected.SurjectiveTube
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Detecting fiberwise surjectivity by pullback on regular fibers
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B}
  (d : E ≃ₗ[ℂ] F × ℂ)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  [T2Space Y] [PreconnectedSpace Y]
  (f : C(↥(fiberTube hp.continuous U), Y)) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
  (hy : 0 < Module.finrank ℚ (RationalCohomology Y 1))

include hpr hs d hf hy

omit [T2Space B] [T2Space M] in
theorem surjective_fibers_of_injective_rationalPullback
    (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {y}))
    (hi : ∀ a : U, a.val ∈ regularValueOpen d hp hpr →
      Injective (RationalCohomology.pullback
        (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) 1))
    (b : U) : Surjective (f.comp (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) b)) := by
  apply surjective_inclusionInTube_of_dense (⟨p, hp.continuous⟩ : C(M, B)) hpr f
    ((dense_regularValueOpen_curve hp d hpr).preimage U.isOpen.isOpenMap_subtypeVal) ?_ b
  intro a ha
  have hreg := (mem_regularValueOpen d hp hpr a.val).mp ha
  exact surjective_regularFiber_of_injective_rationalPullback hp hpr hs d f hf hy a hreg
    (hc a.val hreg) (hi a ha)

end ComplexGeometry
