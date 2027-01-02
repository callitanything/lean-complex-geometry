module

import ComplexGeometry.Sheaf.Cohomology.Scalar.ConstantEvaluation
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Finiteness
import ComplexGeometry.Topology.Betti.BettiDuality
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Constants
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# Betti numbers from complex dimensions of sheaf cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SheafScalars

open CategoryTheory Module TauCeti

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (hX : LocallyContractibleSpace X) [FiniteCWType X]

private theorem finite_dual_tensor (M : Type) [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M] :
    Module.Finite ℂ (Dual ℂ (TensorProduct ℤ ℂ M)) := by infer_instance

include hX

theorem finite_constant (q : ℕ) : FiniteDimensional ℂ ((constant X).H q) := by
  have : Module.Finite ℤ (IntegralHomology X q) := finite_singularHomology_int_of_finiteCWType X q
  have := finite_dual_tensor (IntegralHomology X q)
  exact Module.Finite.equiv (constantDual hX q).symm

theorem finrank_constant (q : ℕ) :
    finrank ℂ ((constant X).H q) = (bettiNumber X q).toNat := by
  have : Module.Finite ℤ (IntegralHomology X q) := finite_singularHomology_int_of_finiteCWType X q
  rw [(constantDual hX q).finrank_eq, Subspace.dual_finrank_eq, bettiNumber_toNat]
  exact congrArg Cardinal.toNat (TensorProduct.isBaseChange ℤ (IntegralHomology X q) ℂ).rank_eq

theorem finiteCohomology_constant : (constant X).FiniteCohomology where
  finite := finite_constant hX
  bounded := by
    filter_upwards [eventually_isZero_singularHomology_of_finiteCWType X
      Singular.integerCoefficients] with q hq
    have : Subsingleton (IntegralHomology X q) := ModuleCat.isZero_iff_subsingleton.mp hq
    exact (constantEvaluation hX q).injective.subsingleton

theorem eulerChar_constant : (constant X).eulerChar = TauCeti.eulerChar X := by
  rw [eulerChar, eulerChar_eq_finsum_finrank_singularHomology X ℚ]
  congr 1
  funext q
  rw [finrank_constant hX, bettiNumber_finiteCW, ENat.toNat_natCast]

end ComplexGeometry.SheafScalars
