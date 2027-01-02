module

public import ComplexGeometryHRR.ToddFirst
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! The linear Todd term retains the original rational first Chern class. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open MultiplicativeSequence MvPolynomial
variable {X : Type} [TopologicalSpace X]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E] (h : ContinuousHermitianMetric E)

/-- Clear the denominator in the first Todd component. -/
theorem two_smul_todd_one :
    (2 : ℕ) • toddClassComponent E h 1 = rationalChern E h 1 := by
  let q (i : Fin 1) := singularEvenCohomologyOf ℚ X (i.val + 1)
    (rationalChern E h (i.val + 1))
  apply singularEvenCohomologyOf_injective ℚ X 1
  have hq : singularEvenCohomologyOf ℚ X 1 (toddClassComponent E h 1) =
      MvPolynomial.aeval q (polynomial toddCharacteristicSeries 1) :=
    singularEvenCohomologyOf_weightedPolynomial X (fun i : Fin 1 ↦ i.val + 1)
      (fun i ↦ rationalChern E h (i.val + 1)) _ _
      (polynomial_isWeightedHomogeneous toddCharacteristicSeries 1)
  rw [map_nsmul, hq]
  have hp := congrArg (MvPolynomial.aeval q) todd_polynomial_one
  rw [map_mul, map_ofNat, MvPolynomial.aeval_X] at hp
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  exact hp

end IndexInterop
