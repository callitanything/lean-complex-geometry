module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Boundary terms in the alternating cohomology sum of a short exact sequence
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}

variable (hS : S.ShortExact)
  (h₁ : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₁ q))
  (h₂ : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₂ q))
  (h₃ : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₃ q))

include h₁ h₂ h₃

theorem moduleCohomology_finrank_difference (q : ℕ) :
    (finrank ℂ (moduleCohomology S.X₁ q) : ℤ) - finrank ℂ (moduleCohomology S.X₂ q) +
      finrank ℂ (moduleCohomology S.X₃ q) =
    (finrank ℂ (moduleCohomologyMap q S.f).ker : ℤ) +
      finrank ℂ (moduleCohomologyδ hS q).range := by
  have := h₁ q
  have := h₂ q
  have := h₃ q
  have ha := (moduleCohomologyMap q S.f).finrank_range_add_finrank_ker
  have hb := (moduleCohomologyMap q S.g).finrank_range_add_finrank_ker
  have hc := (moduleCohomologyδ hS q).finrank_range_add_finrank_ker
  rw [(moduleCohomologyMap_exact hS q).linearMap_ker_eq] at hb
  rw [(moduleCohomologyMap_exact_δ hS q).linearMap_ker_eq] at hc
  omega

theorem moduleEulerChar_partial_sum (n : ℕ) :
    (∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology S.X₁ q)) -
    (∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology S.X₂ q)) +
    (∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology S.X₃ q)) =
    (-1 : ℤ) ^ n * finrank ℂ (moduleCohomologyδ hS n).range := by
  induction n with
  | zero =>
    have hk : (moduleCohomologyMap 0 S.f).ker = ⊥ :=
      LinearMap.ker_eq_bot.mpr (moduleCohomologyMap_injective_zero hS)
    have he := moduleCohomology_finrank_difference hS h₁ h₂ h₃ 0
    rw [hk,finrank_bot] at he
    simpa using he
  | succ n ih =>
    have he := moduleCohomology_finrank_difference hS h₁ h₂ h₃ (n+1)
    rw [(moduleCohomologyδ_exact hS n).linearMap_ker_eq] at he
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f := fun q ↦ (-1 : ℤ) ^ q *
      finrank ℂ (moduleCohomology S.X₂ q)),Finset.sum_range_succ (f := fun q ↦
      (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology S.X₃ q)),pow_succ]
    linear_combination ih - (-1 : ℤ) ^ n * he

end ComplexGeometry
