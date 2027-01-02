module

import ComplexGeometry.LineBundle.Root.Cover.Cohomology
import ComplexGeometry.LineBundle.Cohomology.ChernEuler
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.LineBundle.Root.Local
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Divisor.Structure.DivisorEuler

/-!
# Euler characteristic of a root covering
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [T2Space M] [FiniteDimensional ℂ E] [CompactSpace M]

/-- Truncate all the alternating sums at a common bound. -/
theorem structureEulerChar_eq_sum :
    structureEulerChar E (L.Root s hn hs) =
      ∑ i : Fin n, (L.power (-(i.val : ℤ))).holomorphicEulerChar := by
  have ha : ∀ᶠ k in atTop, ∀ i : Fin n,
      (L.power (-(i.val : ℤ))).holomorphicEulerChar =
        ∑ q ∈ Finset.range k, (-1 : ℤ)^q *
          finrank ℂ ((L.power (-(i.val : ℤ))).cohomology q) :=
    eventually_all.mpr fun i ↦ (L.power (-(i.val : ℤ))).eventually_holomorphicEulerChar_eq_sum
  obtain ⟨k,hk,hi⟩ := ((trivial E (L.Root s hn hs)).eventually_holomorphicEulerChar_eq_sum.and ha).exists
  rw [structureEulerChar,hk]
  simp_rw [hi,finrank_cohomology, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Vanishing of the integral first Chern class permits deformation to the trivial line. -/
theorem structureEulerChar_eq_mul (h : L.firstChern = 0) :
    structureEulerChar E (L.Root s hn hs) = n * structureEulerChar E M := by
  rw [structureEulerChar_eq_sum]
  have he (i : Fin n) : (L.power (-(i.val : ℤ))).holomorphicEulerChar =
      structureEulerChar E M := by
    apply holomorphicEulerChar_eq_of_firstChern_eq_zero
    rw [firstChern_power,h,smul_zero]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ComplexGeometry.LineCocycle.Root
