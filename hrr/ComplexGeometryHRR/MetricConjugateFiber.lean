module

public import ComplexGeometryHRR.CotangentHRR
public import ComplexGeometryHRR.ConjugateBundle
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-! The Hermitian pairing is complex linear from the conjugate space to
the algebraic dual, with the original positive form. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open scoped InnerProductSpace
variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Riesz duality with the conjugate scalar action and the actual algebraic dual. -/
def conjugateMetricFiberEquiv : Bar V ≃ₗ[ℂ] Module.Dual ℂ V :=
  ((Bar.conjugate V).symm.trans (InnerProductSpace.toDual ℂ V).toLinearEquiv).trans
    LinearMap.toContinuousLinearMap.symm

theorem conjugateMetricFiberEquiv_apply (v : Bar V) (w : V) :
    conjugateMetricFiberEquiv V v w = inner ℂ ((Bar.conjugate V).symm v) w := rfl

end IndexInterop
