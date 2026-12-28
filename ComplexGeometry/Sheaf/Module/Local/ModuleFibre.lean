module

public import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
public import ComplexGeometry.Curve.Germ.CurveGermParameter

/-!
# The fibre of a holomorphic module at a point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory holomorphicGerms
open scoped moduleStalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {x : X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

instance moduleStalkScalarTower : IsScalarTower ℂ (holomorphicGerms E x) (moduleStalk A x) :=
  IsScalarTower.of_algebraMap_smul (fun c v ↦ constants_smul_moduleStalk c v)

variable (A x) in
/-- The product of the maximal ideal with the stalk, viewed over the ground field. -/
def moduleFibreKernel : Submodule ℂ (moduleStalk A x) :=
  (IsLocalRing.maximalIdeal (holomorphicGerms E x) •
    (⊤ : Submodule (holomorphicGerms E x) (moduleStalk A x))).restrictScalars ℂ

variable (A x) in
/-- Specialization of the module at a point. -/
abbrev moduleFibre := moduleStalk A x ⧸ moduleFibreKernel A x

variable (A x) in
abbrev moduleFibreMap : moduleStalk A x →ₗ[ℂ] moduleFibre A x :=
  (moduleFibreKernel A x).mkQ

theorem moduleFibreMap_smul (u : holomorphicGerms E x) (v : moduleStalk A x) :
    moduleFibreMap A x (u • v) = value u • moduleFibreMap A x v := by
  rw [← map_smul, ← constants_smul_moduleStalk, ← sub_eq_zero, ← map_sub, ← sub_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [moduleFibreKernel, Submodule.restrictScalars_mem]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, holomorphicGerms.isUnit_iff, map_sub,
    show value (constants E x (value u)) = value u from rfl, sub_self]
  exact not_not.mpr rfl

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {b : B} {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}

theorem mem_moduleFibreKernel_iff (v : moduleStalk N b) :
    v ∈ moduleFibreKernel N b ↔ ∃ w : moduleStalk N b, parameter b • w = v := by
  have hi : IsLocalRing.maximalIdeal (holomorphicGerms ℂ b) = Ideal.span {parameter b} := by
    ext u
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, holomorphicGerms.isUnit_iff,
      Ideal.mem_span_singleton, parameter_dvd_iff, not_not]
  rw [moduleFibreKernel, Submodule.restrictScalars_mem, hi, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

end ComplexGeometry
