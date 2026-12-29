module

public import ComplexGeometry.Sheaf.InverseImage.Germ.OnStalkLinear
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk

/-!
# The linear change of source for a local scalar equation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.OpenImage

open CategoryTheory Opposite Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open holomorphicGerms
open scoped moduleStalk

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L M : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U : Opens X} {x : X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem exists_stalkEquiv_of_equation (g : L ⟶ M) (hx : x ∈ U)
    (a : HolomorphicFunction E U) (e : restrict U M ≅ restrict U L)
    (h : e.hom ≫ (resF U _).map g = (localScalar a).app (restrict U M)) :
    ∃ σ : moduleStalk M x ≃ₗ[ℂ] moduleStalk L x,
      ∀ v, moduleStalkMap x g (σ v) = ofOpen E hx a • v := by
  refine ⟨onStalkEquiv hx e,fun v ↦ ?_⟩
  change moduleStalkMap x g (onStalk e.hom hx v) = _
  rw [← onStalk_global hx g, ← onStalk_comp, h, onStalk_scalar]

end ComplexGeometry.OpenImage
