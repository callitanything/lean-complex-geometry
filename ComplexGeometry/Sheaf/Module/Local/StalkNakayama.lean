module

import ComplexGeometry.Sheaf.Module.Local.FiniteModuleStalk
import ComplexGeometry.Algebra.LocalRing.SurjectiveNonunit
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct

/-!
# Nakayama vanishing for a stalk of finite type
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory holomorphicGerms
open scoped moduleStalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {U : Opens X} {x : X} {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem subsingleton_moduleStalk_of_surjective_smul (h : A.IsFiniteType) (hx : x ∈ U)
    (t : HolomorphicFunction E U) (ht : t ⟨x,hx⟩ = 0)
    (hs : Surjective (fun v : moduleStalk A x ↦ ofOpen E hx t • v)) :
    Subsingleton (moduleStalk A x) := by
  let := finite_moduleStalk h x
  apply subsingleton_of_surjective_smul_nonunit _ hs
  rw [holomorphicGerms.isUnit_iff, value_ofOpen, ht]
  exact not_not.mpr rfl

end ComplexGeometry
