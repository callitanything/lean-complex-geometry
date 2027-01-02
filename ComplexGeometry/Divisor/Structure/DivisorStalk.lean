module

public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Tensor.Map
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Multiplication by a second equation on a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

namespace LineCocycle

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (s : L.sections) (t : K.sections) (A : LineCocycle E M ν) (x : M)

theorem contractSection_exchange :
    (contractSection s (K.homLine A)).moduleMap ≫ (contractSection t A).moduleMap =
      ((contractSection t A).tensorLeft (L.power (-1))).moduleMap ≫ (contractSection s A).moduleMap := by
  apply moduleMap_ext
  intro U u
  apply Subtype.ext
  funext y
  change (contractSection t A).val y.val * ((contractSection s (K.homLine A)).val y.val * u.val y) =
    (contractSection s A).val y.val * ((contractSection t A).val y.val * u.val y)
  simp only [contractSection_apply,mul_left_comm]

/-- Multiplication by the second section on the module of the first divisor. -/
def divisorContract : divisorModule s (K.homLine A) ⟶ divisorModule s A :=
  cokernel.desc _ ((contractSection t A).moduleMap ≫ divisorProjection s A) (by
    rw [← Category.assoc,contractSection_exchange,Category.assoc,
      contractSection_comp_divisorProjection,comp_zero])

theorem divisorProjection_comp_divisorContract :
    divisorProjection s (K.homLine A) ≫ divisorContract s t A =
      (contractSection t A).moduleMap ≫ divisorProjection s A :=
  cokernel.π_desc _ _ _

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- Project a germ expressed in the frame at the point onto the restricted line. -/
def divisorGerm : holomorphicGerms E x →ₗ[ℂ] moduleStalk (divisorModule s A) x :=
  (moduleStalkMap x (divisorProjection s A)).comp (A.stalkEquiv x).symm.toLinearMap

theorem surjective_divisorGerm : Surjective (divisorGerm s A x) :=
  (surjective_moduleStalkMap x (divisorProjection s A)).comp (A.stalkEquiv x).symm.surjective

theorem divisorGerm_eq_zero_iff (u : holomorphicGerms E x) :
    divisorGerm s A x u = 0 ↔ sectionGerm s x ∣ u := by
  change moduleStalkMap x (divisorProjection s A) ((A.stalkEquiv x).symm u) = 0 ↔ _
  rw [exact_cokernel_moduleStalkMap x (contractSection s A).moduleMap]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨(L.homLine A).stalkEquiv x v, ?_⟩
    rw [← stalkEquiv_contractSection,hv,LinearEquiv.apply_symm_apply]
  · rintro ⟨v,rfl⟩
    refine ⟨((L.homLine A).stalkEquiv x).symm v, (A.stalkEquiv x).injective ?_⟩
    rw [stalkEquiv_contractSection,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem divisorContract_divisorGerm (u : holomorphicGerms E x) :
    moduleStalkMap x (divisorContract s t A) (divisorGerm s (K.homLine A) x u) =
      divisorGerm s A x (sectionGerm t x * u) := by
  let v := ((K.homLine A).stalkEquiv x).symm u
  change moduleStalkMap x _ (moduleStalkMap x (divisorProjection s (K.homLine A)) v) =
    moduleStalkMap x (divisorProjection s A) ((A.stalkEquiv x).symm _)
  rw [← moduleStalkMap_comp,divisorProjection_comp_divisorContract,moduleStalkMap_comp]
  apply congrArg
  apply (A.stalkEquiv x).injective
  rw [stalkEquiv_contractSection,LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.apply_symm_apply]

end LineCocycle

end ComplexGeometry
