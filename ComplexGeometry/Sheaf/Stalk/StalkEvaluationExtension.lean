module

public import ComplexGeometry.Sheaf.StructureResolution.StructureStalkValue

/-!
# Extending evaluation to a larger stalk
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer
open LineCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {J Q : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ J) [Mono f]

theorem exists_extend_scalar_of_injective {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (α : V →ₗ[ℂ] W) (hi : Function.Injective α) (v : V →ₗ[ℂ] ℂ) :
    ∃ w : W →ₗ[ℂ] ℂ, ∀ a, w (α a) = v a := by
  obtain ⟨β,h⟩ := α.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨v.comp β, fun a ↦ congrArg v (DFunLike.congr_fun h a)⟩

/-- A pointwise linear extension of evaluation. There is no compatibility
between the choices of complements at different points. -/
def stalkEvaluationExtension (x : X) : moduleStalk J x →ₗ[ℂ] ℂ :=
  (exists_extend_scalar_of_injective (moduleStalkMap x f) (injective_moduleStalkMap x f)
    (structureStalkValue E x)).choose

theorem stalkEvaluationExtension_apply (v : moduleStalk OX x) :
    stalkEvaluationExtension f x (moduleStalkMap x f v) = structureStalkValue E x v :=
  (exists_extend_scalar_of_injective (moduleStalkMap x f) (injective_moduleStalkMap x f)
    (structureStalkValue E x)).choose_spec v

theorem stalkEvaluationExtension_germ (hx : x ∈ U) (v : HolomorphicFunction E U) :
    stalkEvaluationExtension f x (moduleGerm J hx (action f U v)) = v ⟨x,hx⟩ := by
  rw [← structureStalkValue_germ hx v, ← stalkEvaluationExtension_apply f]
  exact congrArg (stalkEvaluationExtension f x) (moduleStalkMap_germ f hx v).symm

end ComplexGeometry
