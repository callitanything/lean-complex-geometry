module

import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finite generation from a nonempty analytic complement
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [PreconnectedSpace X] {U : Opens X}

theorem IsAnalyticComplement.moduleFinite_firstHomology (h : IsAnalyticComplement E F U)
    (hn : (U : Set X).Nonempty) [Module.Finite ℤ (FirstHomology U)] :
    Module.Finite ℤ (FirstHomology X) := by
  let j : FirstHomology U →ₗ[ℤ] FirstHomology X := {
    toFun := FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))
    map_add' := (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))).map_add
    map_smul' := by
      intro c x
      change (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)))
        ((inferInstance : Module ℤ (FirstHomology U)).smul c x) =
        (inferInstance : Module ℤ (FirstHomology X)).smul c
          ((FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) x)
      rw [int_smul_eq_zsmul, int_smul_eq_zsmul]
      exact (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))).map_zsmul c x }
  exact Module.Finite.of_surjective j (h.surjective_firstHomology_map hn)

end ComplexGeometry
