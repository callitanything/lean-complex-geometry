module

public import ComplexGeometry.Algebra.LocalRing.ParameterPresentation
public import ComplexGeometry.Curve.Germ.Principal
public import ComplexGeometry.Sheaf.Module.Local.ModuleFibre
public import ComplexGeometry.Sheaf.Module.Local.FiniteModuleStalk

/-!
# Multiplication by a local parameter on a coherent stalk
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module holomorphicGerms
open scoped moduleStalk

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)) (b : B)

/-- The subspace killed by one multiplication by the parameter. -/
abbrev moduleParameterKernel :=
  (parameterAction ℂ (moduleStalk N b) (parameter b)).ker

theorem range_parameterAction_moduleStalk :
    (parameterAction ℂ (moduleStalk N b) (parameter b)).range =
      moduleFibreKernel N b := by
  ext v
  exact (mem_moduleFibreKernel_iff v).symm

variable {N} in
theorem finiteDimensional_moduleParameterKernel (hf : N.IsFiniteType) :
    FiniteDimensional ℂ (moduleParameterKernel N b) ∧
    FiniteDimensional ℂ (moduleFibre N b) ∧
      finrank ℂ (moduleFibre N b) =
        finrank (holomorphicGerms ℂ b) (moduleStalk N b) + finrank ℂ (moduleParameterKernel N b) := by
  let := finite_moduleStalk hf b
  let := isPrincipalIdealRing_curve b
  have hn : parameter b ≠ 0 := by
    intro h
    exact one_ne_zero ((parameter_mul_eq_zero_iff (1 : holomorphicGerms ℂ b)).mp (by rw [h,zero_mul]))
  have h := finiteDimensional_parameterAction (M := moduleStalk N b) value hn parameter_dvd_iff
  rw [range_parameterAction_moduleStalk] at h
  exact h

end ComplexGeometry
