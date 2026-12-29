module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineDimensions
public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineDegreeZero
public import ComplexGeometry.Divisor.Structure.DivisorEuler

/-!
# Cancellation of the parameter kernels in the Euler characteristic of a fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Module LineCocycle holomorphicGerms
open scoped moduleStalk

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] (hpr : IsProperMap p)

local notation "s" => fibreDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

include hd hpr

theorem fibreLineEuler_partial_sum (n : ℕ) :
    (∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology (divisorModule s K) q)) +
      (-1 : ℤ) ^ n * finrank ℂ (moduleParameterKernel (R n) b) =
    ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * finrank (holomorphicGerms ℂ b) (moduleStalk (R q) b) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,finrank_moduleParameterKernel_zeroImage hp b K hd,
      Nat.cast_zero,mul_zero,add_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih,
      finrank_fibreLineCohomology hp b K hd hpr n, Nat.cast_add, Nat.cast_add, pow_succ]
    ring

theorem fibreLineEuler_eq_sum {n : ℕ}
    (hz : ∀ q, n ≤ q → Subsingleton (moduleCohomology (divisorModule s K) q)) :
    moduleEulerChar (divisorModule s K) =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * finrank (holomorphicGerms ℂ b) (moduleStalk (R q) b) := by
  have := subsingleton_imageStalk_of_subsingleton_fibreLine hp b K hd hpr n (hz n le_rfl)
  rw [moduleEulerChar_eq_sum hz, ← fibreLineEuler_partial_sum hp b K hd hpr n,
    show finrank ℂ (moduleParameterKernel (R n) b) = 0 from finrank_zero_of_subsingleton,
    Nat.cast_zero, mul_zero, add_zero]

end ComplexGeometry
