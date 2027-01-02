module

import ComplexGeometry.Sheaf.Module.Curve.StalkRank
public import ComplexGeometry.Sheaf.Module.Curve.StalkParameter
public import ComplexGeometry.Sheaf.Coherent.Basic

/-!
# The specialization index of a coherent module on a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module holomorphicGerms
open scoped moduleStalk

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}

/-- Use the quotient and the kernel of the same multiplication. This
also applies when the module has sections supported at a point. -/
theorem finrank_moduleFiber_sub_kernel (hf : N.IsFiniteType) (b : B) :
    (finrank ℂ (moduleFiber N b) : ℤ) - finrank ℂ (moduleParameterKernel N b) =
      finrank (holomorphicGerms ℂ b) (moduleStalk N b) := by
  rw [(finiteDimensional_moduleParameterKernel b hf).2.2, Nat.cast_add, add_sub_cancel_right]

theorem finrank_moduleStalk_eq_of_preconnected [PreconnectedSpace B]
    (hc : IsCoherent N) (b c : B) :
    finrank (holomorphicGerms ℂ b) (moduleStalk N b) =
      finrank (holomorphicGerms ℂ c) (moduleStalk N c) :=
  (isLocallyConstant_finrank_moduleStalk hc).apply_eq_of_preconnectedSpace b c

theorem finrank_moduleFiber_sub_kernel_eq_of_preconnected [PreconnectedSpace B]
    (hc : IsCoherent N) (b c : B) :
    (finrank ℂ (moduleFiber N b) : ℤ) - finrank ℂ (moduleParameterKernel N b) =
      (finrank ℂ (moduleFiber N c) : ℤ) - finrank ℂ (moduleParameterKernel N c) := by
  rw [finrank_moduleFiber_sub_kernel hc.1 b, finrank_moduleFiber_sub_kernel hc.1 c,
    finrank_moduleStalk_eq_of_preconnected hc b c]

end ComplexGeometry
