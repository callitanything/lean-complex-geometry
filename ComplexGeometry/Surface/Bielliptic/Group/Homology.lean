module

public import ComplexGeometry.Surface.Bielliptic.Classification.Index
import ComplexGeometry.Surface.Bielliptic.Group.Commutator
import ComplexGeometry.Algebra.GroupExtension.Central.SplitAbelianization
import ComplexGeometry.Algebra.AbelianGroup.TorsionSummand
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
import ComplexGeometry.Surface.Bielliptic.Classification.ProductQuotient
import ComplexGeometry.Topology.Covering.Deck.CoverTower

/-!
# Integral first homology and uniqueness of the two orders

The free part comes from the horizontal periods. The order of the
torsion subgroup determines the degree of the extra translation cover
once the canonical order is known.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry.BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y} (h : d.IsPresentation E π)

include h

theorem firstHomology : Nonempty (FirstHomology Y ≃+ (Fin 2 → ℤ) × d.Coinvariants) := by
  have := h.universal.surjective.pathConnectedSpace h.universal.continuous
  let y := (π ∘ d.project) 0
  obtain ⟨e⟩ := nonempty_fundamentalGroup_equiv_of_quotient h.universal y
  obtain ⟨hd, hl⟩ := h.horizontal_lattice
  obtain ⟨f⟩ := split_abelianization_of_subgroup h.vertical h.displacement
    h.displacement_surjective h.ker_displacement d.derivedPeriods h.vertical_mem_commutator_iff
  let B := horizontalPeriods (π ∘ d.project)
  have := ZLattice.module_free ℝ B
  have := ZLattice.module_finite ℝ B
  let b := finBasisOfFinrankEq ℤ B
    (show finrank ℤ B = 2 by rw [ZLattice.rank ℝ B, Complex.finrank_real_complex])
  exact ⟨(((firstHomologyEquivAbelianization y).trans e.abelianizationCongr.toAdditive).trans
    f).trans (b.equivFun.toAddEquiv.prodCongr (AddEquiv.refl _))⟩

theorem torsion :
    Nonempty (AddCommGroup.torsion (FirstHomology Y) ≃+ d.Coinvariants) := by
  have := d.finite_coinvariants
  obtain ⟨e⟩ := h.firstHomology
  exact torsion_equiv_finite_summand e

theorem card_torsion :
    m * Nat.card (AddCommGroup.torsion (FirstHomology Y)) = rotationIndex n := by
  obtain ⟨e⟩ := h.torsion
  rw [Nat.card_congr e.toEquiv, d.card_mul_order]

theorem unique_orders [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]
    (hE : finrank ℂ E = 2)
    {r s : ℕ} {e : BiellipticData r s} {q : e.Product → Y} (hq : e.IsPresentation E q) :
    n = r ∧ m = s := by
  have hn := (h.classify hE).2.symm.trans (hq.classify hE).2
  refine ⟨hn, ?_⟩
  have ht : 0 < Nat.card (AddCommGroup.torsion (FirstHomology Y)) := by
    obtain ⟨a⟩ := h.torsion
    rw [Nat.card_congr a.toEquiv]
    exact d.card_positive
  apply Nat.eq_of_mul_eq_mul_right ht
  exact h.card_torsion.trans ((congrArg rotationIndex hn).trans hq.card_torsion.symm)

end ComplexGeometry.BiellipticData.IsPresentation
