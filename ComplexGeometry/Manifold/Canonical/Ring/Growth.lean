module

public import ComplexGeometry.Manifold.Canonical.Section.Products
public import ComplexGeometry.Algebra.Polynomial.IndependentMonomials
public import ComplexGeometry.Algebra.Polynomial.PolynomialGrowth
public import ComplexGeometry.Algebra.Polynomial.TranscendenceBound
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# A bound on the Kodaira dimension from the growth of the plurigenera

The generators in a hypothetical independent family can have mixed
degrees. The sum of their degrees bounds the degree of every product
in the unit box, and scales linearly with the size of the box.
-/

public section

open Function Polynomial Module Algebra
open scoped Manifold ContDiff ENat

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]
  (d C : ℕ) (h : ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) ^ d)

include h

theorem canonicalRing_trdeg_le_of_plurigenus_bound :
    trdeg ℂ (canonicalRing E M) ≤ ((d + 1 : ℕ) : Cardinal) := by
  apply trdeg_le_nat_of_not_algebraicIndependent (d + 1)
  intro x hx
  let D := ∑ i, (x i).val.natDegree
  obtain ⟨n, hn, hgt⟩ := exists_gt_polynomial_bound d C D
  let y : (Fin (d + 1 + 1) → Fin n) → canonicalRing E M :=
    fun m ↦ ∏ i, x i ^ (m i : ℕ)
  have hy : LinearIndependent ℂ y := linearIndependent_monomial_box hx n
  have hdeg : ∀ m, (y m).val.natDegree ≤ n * D := fun m ↦ natDegree_canonical_product_le x n m
  have hcard := card_le_finrank_canonicalTruncation y hy hdeg
  have hbound := finrank_canonicalTruncation_le_of_plurigenus (E := E) (M := M) (n * D) d C h
  have hcard' : n ^ (d + 2) ≤ C * (n * D + 1) ^ (d + 1) := by
    simpa [Fintype.card_fun, Fintype.card_fin, Nat.add_assoc] using hcard.trans hbound
  exact (not_le_of_gt hgt) hcard'

theorem kodairaDimension_le_of_plurigenus_bound :
    kodairaDimension E M ≤ (d : WithBot ℕ∞) := by
  have hh := Cardinal.toENat.monotone (canonicalRing_trdeg_le_of_plurigenus_bound d C h)
  have hh' : Cardinal.toENat (trdeg ℂ (canonicalRing E M)) ≤ (d + 1 : ℕ∞) := by
    simpa using hh
  unfold kodairaDimension
  dsimp only
  split
  · exact bot_le
  · change (↑(Cardinal.toENat (trdeg ℂ (canonicalRing E M)) - 1) : WithBot ℕ∞) ≤ ↑(d : ℕ∞)
    rw [WithBot.coe_le_coe]
    apply tsub_le_iff_right.mpr
    simpa using hh'

end ComplexGeometry
