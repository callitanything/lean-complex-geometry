module

public import ComplexGeometry.Curve.Degree.Basic
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Curve.RiemannRoch.DivisorIndex

/-!
# Riemann–Roch for a holomorphic line on a compact connected smooth curve

The genus is the first cohomology dimension of the structure sheaf.
This is the cohomological form of the theorem. Replacing first cohomology
by sections of the Serre dual line requires a separate duality theorem.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open Module

namespace ComplexGeometry

/-- Analytic genus of a smooth compact connected curve. -/
def curveGenus (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] : ℕ :=
  finrank ℂ ((LineCocycle.trivial ℂ B).cohomology 1)

namespace LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

omit [T2Space B] in
theorem index01_trivial : (trivial ℂ B).index01 = 1 - (curveGenus B : ℤ) := by
  rw [index01_eq, (isTrivial_trivial ℂ B).finrank_eq_one]
  rfl

variable {ι : Type*} (L : LineCocycle ℂ B ι)

theorem index01_eq_degree : L.index01 = L.degree + 1 - curveGenus B := by
  obtain ⟨D, hD⟩ := L.exists_divisor
  calc
    L.index01 = (CurveDivisor.line D).index01 := (index01_eq_of_picardClass hD).symm
    _ = (trivial ℂ B).index01 + CurveDivisor.degree D := index01_divisor D
    _ = L.degree + 1 - curveGenus B := by
      rw [index01_trivial, ← degree_divisor D, degree_eq_of_picardClass hD]
      omega

/-- The cohomological Riemann–Roch formula, with the degree defined by divisors. -/
theorem riemannRoch :
    (finrank ℂ L.sections : ℤ) - finrank ℂ (L.cohomology 1) =
      L.degree + 1 - curveGenus B := by
  rw [← index01_eq]
  exact L.index01_eq_degree

theorem degree_add_one_sub_genus_le_finrank :
    L.degree + 1 - curveGenus B ≤ (finrank ℂ L.sections : ℤ) := by
  have hh := L.riemannRoch
  have hn : (0 : ℤ) ≤ (finrank ℂ (L.cohomology 1) : ℤ) := Int.natCast_nonneg _
  omega

theorem exists_section_of_genus_le_degree (h : (curveGenus B : ℤ) ≤ L.degree) :
    ∃ s : L.sections, s ≠ 0 := by
  apply exists_section_of_index01_pos
  rw [L.index01_eq_degree]
  omega

end LineCocycle

theorem CurveDivisor.riemannRoch {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    (D : Function.locallyFinsupp B ℤ) :
    (finrank ℂ (line D).sections : ℤ) - finrank ℂ ((line D).cohomology 1) =
      degree D + 1 - curveGenus B := by
  simpa only [LineCocycle.degree_divisor] using (CurveDivisor.line D).riemannRoch

end ComplexGeometry
