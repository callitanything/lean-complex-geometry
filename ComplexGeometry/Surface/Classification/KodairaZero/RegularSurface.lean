module

import ComplexGeometry.Surface.Intersection.Pairing.Torsion
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Tensor.PowerHomDimension
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
import ComplexGeometry.Surface.Intersection.NegativePower

/-!
# Torsion canonical bundle and irregularity zero in algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)
  (ht : 0 < canonicalOrder E X)
  (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)

include d ha ht hq

/-- In irregularity zero the three-term sum for twice the canonical
line is positive. Order greater than two would force a top-degree excess. -/
theorem canonicalOrder_le_two_of_irregularity_zero_or_excess :
    canonicalOrder E X ≤ 2 ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases h : canonicalOrder E X ≤ 2
  · exact .inl h
  right
  have hn : ¬ (canonicalOrder E X : ℤ) ∣ 2 := by
    intro h₂
    have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) h₂
    omega
  have hn' : ¬ (canonicalOrder E X : ℤ) ∣ 1 - 2 := by
    intro he
    have hd : (canonicalOrder E X : ℤ) ∣ 2 := by
      convert dvd_mul_of_dvd_left he (-2 : ℤ) using 1
      norm_num
    exact hn hd
  have he := ((isTorsion_canonicalLine_iff E X).mpr ht).three_terms_power d ha 2
  rw [hq,canonicalLine_sections,finrank_canonicalPower_of_order E X ht,ite_eq_right hn] at he
  apply exists_centered_second_excess (L := (canonicalLine E X).power 2)
  rw [finrank_homLine_power_self,canonicalLine_sections,
    finrank_canonicalPower_of_order E X ht,ite_eq_right hn']
  omega

theorem k3_or_enriques_of_irregularity_zero_or_excess :
    IsK3Surface E X ∨ IsEnriquesSurface E X ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  have hX : IsCompactComplexSurface E X :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩
  rcases canonicalOrder_le_two_of_irregularity_zero_or_excess d ha ht hq with hl | he
  · by_cases h : canonicalOrder E X = 1
    · apply Or.inl
      rw [isK3Surface_iff, isTrivial_iff_orderOf_eq_one, orderOf_canonicalLine]
      exact ⟨hX,h,hq⟩
    have hb := firstBetti_le_twice_irregularity E X
    exact Or.inr (Or.inl ⟨hX,by simpa [hq] using hb,by omega⟩)
  exact .inr (.inr he)

end ComplexGeometry
