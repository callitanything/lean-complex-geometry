module

import ComplexGeometry.Sheaf.Cohomology.CohomologyBound
public import ComplexGeometry.Sheaf.Cohomology.Euler.Index01
public import Mathlib.Algebra.BigOperators.Finprod
public import ComplexGeometry.Sheaf.Coherent.Basic

/-!
# The holomorphic Euler characteristic of a coherent module

Only when the dimensions are finite and eventually zero do we interpret
the finite-support sum as an Euler characteristic.

The base lies in `Type` as in `moduleCohomology`. The identity for a finite sum uses
only vanishing starting at the cutoff and does not require a coherent sheaf.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

/-- The alternating sum of the complex dimensions of cohomology. -/
@[expose] def moduleEulerChar (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) : ℤ :=
  ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology A q)

theorem moduleEulerChar_eq_of_iso (e : A ≅ B) : moduleEulerChar A = moduleEulerChar B := by
  unfold moduleEulerChar
  congr 1
  funext q
  rw [(moduleCohomologyEquiv q e).finrank_eq]

/-- If cohomology vanishes in degrees `q ≥ n`, sum the terms of the Euler characteristic
in degrees `0` through `n - 1`. The sum is empty when `n = 0`. -/
theorem moduleEulerChar_eq_sum {n : ℕ}
    (h : ∀ q, n ≤ q → Subsingleton (moduleCohomology A q)) :
    moduleEulerChar A =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology A q) := by
  apply finsum_eq_sum_of_support_subset
  intro q hq
  apply Finset.mem_range.mpr
  by_contra! he
  have := h q he
  exact hq (by simp [finrank_zero_of_subsingleton])

theorem moduleEulerChar_eq_index01
    (h : ∀ q, 2 ≤ q → Subsingleton (moduleCohomology A q)) :
    moduleEulerChar A = moduleIndex01 A := by
  rw [moduleEulerChar_eq_sum h]
  simp [Finset.sum_range_succ,moduleIndex01,sub_eq_add_neg]

theorem moduleEulerChar_eq_zero_of_subsingleton
    (h : ∀ q, Subsingleton (moduleCohomology A q)) :
    moduleEulerChar A = 0 := by
  rw [moduleEulerChar_eq_sum (n := 0) (fun q _ ↦ h q)]
  simp

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

theorem IsCoherent.eventually_eulerChar_eq_sum (hA : IsCoherent A) :
    ∀ᶠ n in atTop, moduleEulerChar A =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology A q) := by
  obtain ⟨b,hb⟩ := exists_cohomology_bound E M
  exact (eventually_ge_atTop b).mono fun n hn ↦
    moduleEulerChar_eq_sum (fun q hq ↦ hb A hA q (hn.trans hq))

end ComplexGeometry
