module

public import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Stalk.StalkSection
import Oka.CechColumns

/-!
# Stalk injections and evaluation on the structure module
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

theorem injective_moduleStalkMap (x : X) (f : J ⟶ Q) [Mono f] :
    Function.Injective (moduleStalkMap x f) := by
  intro u v he
  obtain ⟨U,_,hu,s,rfl⟩ := exists_moduleGerm u (Opens.mem_top x)
  obtain ⟨V,_,hv,t,rfl⟩ := exists_moduleGerm v (Opens.mem_top x)
  rw [moduleStalkMap_germ, moduleStalkMap_germ] at he
  obtain ⟨W,hw,i,j,h⟩ := moduleGerm_eq he
  have ha : action f W (rst J i s) = action f W (rst J j t) :=
    (action_res f i s).trans (h.trans (action_res f j t).symm)
  rw [← moduleGerm_res i hw, ← moduleGerm_res j hw, Oka.Grauert.Cech.inj inferInstance W ha]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

variable (E) in
/-- Evaluation at the centre on the stalk of the unit module. -/
def structureStalkValue (x : X) :
    moduleStalk OX x →ₗ[ℂ] ℂ :=
  holomorphicGerms.value.toLinearMap.comp (((trivial E X).stalkEquiv x).toLinearMap.comp
    (moduleStalkMap x (trivialModuleIso E X).inv))

theorem structureStalkValue_germ (hx : x ∈ U) (v : HolomorphicFunction E U) :
    structureStalkValue E x (moduleGerm OX hx v) = v ⟨x,hx⟩ := by
  unfold structureStalkValue
  erw [LinearMap.comp_apply, LinearMap.comp_apply, moduleStalkMap_germ]
  exact (value_stalkEquiv_moduleGerm (trivial E X) hx _).trans
    (trivialModuleIso_inv_apply E X v ⟨x,hx⟩)

end ComplexGeometry
