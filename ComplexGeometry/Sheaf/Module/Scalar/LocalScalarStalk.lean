module

public import ComplexGeometry.Sheaf.InverseImage.Germ.RestrictedStalk
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
public import ComplexGeometry.Sheaf.Open.Restriction.OpenScalarAction
import ComplexGeometry.Sheaf.InverseImage.Germ.RestrictedLinear

/-!
# A scalar multiple of a local isomorphism on stalks
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

theorem coeff_comm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (D : Opens X)
    (a b : Coeff (holomorphicStructureSheaf E X) D) : a * b = b * a :=
  mul_comm (show HolomorphicFunction E D from a) (show HolomorphicFunction E D from b)

abbrev localScalar (a : HolomorphicFunction E U) :=
  scalar (coeff_comm E X) U a

open holomorphicGerms
open scoped moduleStalk

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem onStalk_scalar (hx : x ∈ U) (a : HolomorphicFunction E U) (v : moduleStalk L x) :
    onStalk ((localScalar a).app (restrict U L)) hx v = ofOpen E hx a • v := by
  obtain ⟨V,i,hv,s,rfl⟩ := exists_moduleGerm v hx
  rw [onStalk_germ _ i hv, ← ofOpen_restrict i hv a, ofOpen_smul_moduleGerm]
  exact congrArg (moduleGerm L hv) (onSections_scalar (coeff_comm E X) a i s)

/-- A holomorphic local equation for a sheaf morphism gives the
multiplication map in the local ring after changing the domain. -/
theorem exists_bijective_stalkMap_of_equation (g : L ⟶ M) (hx : x ∈ U)
    (a : HolomorphicFunction E U) (e : restrict U M ≅ restrict U L)
    (h : e.hom ≫ (resF U _).map g = (localScalar a).app (restrict U M)) :
    ∃ σ : moduleStalk M x → moduleStalk L x, Bijective σ ∧
      ∀ v, moduleStalkMap x g (σ v) = ofOpen E hx a • v := by
  refine ⟨onStalk e.hom hx,bijective_onStalk hx e,fun v ↦ ?_⟩
  rw [← onStalk_global hx g, ← onStalk_comp, h, onStalk_scalar]

end OpenImage

end ComplexGeometry
