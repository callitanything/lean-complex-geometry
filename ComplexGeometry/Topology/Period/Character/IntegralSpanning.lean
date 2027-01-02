module

import ComplexGeometry.Algebra.AbelianGroup.IntegralCharacterSystem
import ComplexGeometry.Topology.Period.Character.CochainCharacters
import ComplexGeometry.Topology.Homology.Singular.SingularPairing
public import ANNS.ChapterI.UCTPureTensor
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# Integral generators for degree one with torsion-free coefficients
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open Module ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains

variable (X : Type) [TopologicalSpace X] [Module.Finite ℤ (IntegralHomology X 1)]

theorem exists_integral_spanning_classes (B : Type) [AddCommGroup B]
    [Module.IsTorsionFree ℤ B] :
    ∃ u : Fin (finrank ℤ (IntegralHomology X 1)) → SingularCohomology X ℤ 1,
      ∀ v : SingularCohomology X B 1,
      ∃ c : Fin (finrank ℤ (IntegralHomology X 1)) → (ℤ →ₗ[ℤ] B),
        v = ∑ i, ordinaryCoefficientMap (simplices X) (c i) 1
          (u i) := by
  obtain ⟨z,hz⟩ := exists_integral_character_system (IntegralHomology X 1) B
  let u i := (cohomologyOneEquiv X ℤ).symm (z i)
  refine ⟨u,fun v ↦ ?_⟩
  obtain ⟨c,hc⟩ := hz (cohomologyOneEquiv X B v)
  refine ⟨c,(cohomologyOneEquiv X B).injective ?_⟩
  ext t
  rw [hc,cohomologyOneEquiv_apply]
  change _ = evalSingular X B 1 _ t
  rw [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [evalSingular_coeff]
  have he := cohomologyOneEquiv_apply X ℤ (u i) t
  change cohomologyOneEquiv X ℤ (u i) t = evalSingular X ℤ 1 (u i) t at he
  rw [← he]
  simp only [u,AddEquiv.apply_symm_apply]

end ComplexGeometry.Singular
