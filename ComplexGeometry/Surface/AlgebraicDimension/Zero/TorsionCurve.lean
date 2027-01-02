module

import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.Adjunction.DivisorClassEuler
import ComplexGeometry.Divisor.Structure.RestrictionBound
import ComplexGeometry.LineBundle.Cohomology.ChernEuler
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Cohomology.SerreDuality
import ComplexGeometry.LineBundle.Meromorphic.TorsionDifference
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Torsion restrictions and effective divisors on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι κ : Type*} {F : LineCocycle E X ι} {T : LineCocycle E X κ}
  {s : F.sections}

omit [T2Space X] [CompactSpace X] in
private theorem homLine_sections_subsingleton (hs : s ≠ 0)
    (hT : Subsingleton T.sections) : Subsingleton (F.homLine T).sections := by
  apply not_nontrivial_iff_subsingleton.mp
  intro h
  let := h
  obtain ⟨u, hu⟩ := exists_ne (0 : (F.homLine T).sections)
  have hne : (F.tensorHomIso T).sectionsEquivComplex (F.tensorSections (F.homLine T) s u) ≠ 0 :=
    (map_ne_zero_iff (F.tensorHomIso T).sectionsEquivComplex
      (F.tensorHomIso T).sectionsEquivComplex.injective).mpr (tensorSections_ne_zero hs hu)
  exact hne (hT.elim _ _)

/-- If a line has no nonzero global section, a nonzero section on an effective
divisor produces a section of its negatively twisted adjoint. -/
theorem exists_adjoint_section_of_subsingleton_restriction
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (hχ : structureEulerChar E X = 0) (hs : s ≠ 0)
    (hT : Subsingleton T.sections) (hc : T.firstChern = 0)
    (hdiv : 0 < finrank ℂ (moduleCohomology (divisorModule s T) 0)) :
    ∃ u : ((F.homLine T).homLine (canonicalLine E X)).sections, u ≠ 0 := by
  have hW : Subsingleton (F.homLine T).sections := homLine_sections_subsingleton hs hT
  let := hW
  have h₁ : 0 < finrank ℂ ((F.homLine T).cohomology 1) := by
    have h := finrank_divisorModule_zero_le (dense_nonzero hs) T
    have hzero : finrank ℂ T.sections = 0 := finrank_zero_of_subsingleton
    rw [hzero, zero_add] at h
    omega
  have hself : F.intersectionNumber d F = 0 :=
    F.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      (F.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d F
  have hcan : (canonicalLine E X).intersectionNumber d F = 0 :=
    (canonicalLine E X).intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      ((canonicalLine E X).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d F
  have hgen : arithmeticGenus s = 1 := by
    have h := arithmeticGenus_adjunction_of_ne_zero d hs
    rw [hcan, hself] at h
    omega
  have hTF : T.intersectionNumber d F = 0 :=
    T.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      (T.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d F
  have heuler : (F.homLine T).holomorphicEulerChar = 0 := by
    rw [holomorphicEulerChar_sub_divisor d T (dense_nonzero hs), hTF, hgen,
      T.holomorphicEulerChar_eq_of_firstChern_eq_zero hc, hχ]
    ring
  have hhigh : ∀ q, 3 ≤ q → Subsingleton ((F.homLine T).cohomology q) := by
    intro q hq
    exact (F.homLine T).subsingleton_cohomology_of_finrank_lt (by omega)
  have hthree := (F.homLine T).holomorphicEulerChar_three_terms hhigh
  have hzero : finrank ℂ (F.homLine T).sections = 0 := finrank_zero_of_subsingleton
  rw [heuler, hzero] at hthree
  have h₂ : 0 < finrank ℂ ((F.homLine T).cohomology 2) := by omega
  have hdual := (F.homLine T).finrank_top_cohomology
  rw [d] at hdual
  have hp : 0 < finrank ℂ ((F.homLine T).homLine (canonicalLine E X)).sections := by omega
  let := ((F.homLine T).homLine (canonicalLine E X)).finiteDimensional_sections
  let := finrank_pos_iff.mp hp
  exact exists_ne 0

/-- A nonzero section on the full effective divisor produces a section of the
adjoint of the negatively twisted torsion line. -/
theorem exists_adjoint_section_of_torsion_restriction
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (hχ : structureEulerChar E X = 0) (hs : s ≠ 0)
    (ht : T.IsTorsion) (hn : ¬ T.IsTrivial) (hc : T.firstChern = 0)
    (hdiv : 0 < finrank ℂ (moduleCohomology (divisorModule s T) 0)) :
    ∃ u : ((F.homLine T).homLine (canonicalLine E X)).sections, u ≠ 0 := by
  have hT : Subsingleton T.sections := by
    rw [ht.sections_eq_bot hn]
    infer_instance
  exact exists_adjoint_section_of_subsingleton_restriction d hb hχ hs hT hc hdiv

/-- On a surface of algebraic dimension zero, a third-order topologically
trivial line and its inverse cannot both have nonzero restrictions to the
same effective divisor. -/
theorem not_both_torsion_restrictions
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hs : s ≠ 0) (hc : T.firstChern = 0) (ho : orderOf T.picardClass = 3) :
    ¬ (0 < finrank ℂ (moduleCohomology (divisorModule s T) 0) ∧
      0 < finrank ℂ (moduleCohomology (divisorModule s (T.power (-1))) 0)) := by
  intro ⟨hT,hTi⟩
  have ht : T.IsTorsion := ⟨3, by decide, (T.isTrivial_natPower_iff 3).mpr (by rw [ho])⟩
  have hn : ¬ T.IsTrivial := by
    rw [T.isTrivial_iff_orderOf_eq_one, ho]
    decide
  have hti : (T.power (-1)).IsTorsion := by
    rw [isTorsion_iff_isOfFinOrder, picardClass_power]
    exact (T.isTorsion_iff_isOfFinOrder.mp ht).zpow
  have hni : ¬ (T.power (-1)).IsTrivial := by
    rw [T.isTrivial_power_iff, ho]
    norm_num
  have hci : (T.power (-1)).firstChern = 0 := by
    rw [firstChern_power, hc, smul_zero]
  obtain ⟨u,hu⟩ := exists_adjoint_section_of_torsion_restriction d hb hχ hs ht hn hc hT
  obtain ⟨v,hv⟩ := exists_adjoint_section_of_torsion_restriction d hb hχ hs hti hni hci hTi
  have ht2 : (T.power 2).IsTorsion := by
    rw [isTorsion_iff_isOfFinOrder, picardClass_power]
    exact (T.isTorsion_iff_isOfFinOrder.mp ht).zpow
  have hn2 : ¬ (T.power 2).IsTrivial := by
    rw [T.isTrivial_power_iff, ho]
    norm_num
  have he : ((F.homLine T).homLine (canonicalLine E X)).picardClass *
      (T.power 2).picardClass =
        ((F.homLine (T.power (-1))).homLine (canonicalLine E X)).picardClass := by
    simp only [homLine, picardClass_tensor, picardClass_power, zpow_neg_one, zpow_ofNat,
      mul_inv_rev, inv_inv]
    calc
      _ = (T.picardClass⁻¹ * T.picardClass ^ 2) *
          (F.picardClass * (canonicalLine E X).picardClass) := by ac_rfl
      _ = _ := by simp [pow_two, mul_assoc, mul_comm]
  have hh := subsingleton_of_torsion_difference ha ht2 hn2 hv he
  exact hu (hh.elim _ _)

end ComplexGeometry.LineCocycle
