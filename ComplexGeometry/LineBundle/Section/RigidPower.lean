module

import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Divisor.Equation.PowerDivisibility
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Effective classes and a single one-dimensional power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : A.sections} {t : B.sections}

omit [ConnectedSpace X] in
theorem dividesSection_of_finrank_le_one_of_picardClass_eq (hs : s ≠ 0)
    (t : B.sections) (hb : finrank ℂ B.sections ≤ 1)
    (he : A.picardClass = B.picardClass) : DividesSection s t := by
  obtain ⟨e⟩ := (A.picardClass_eq_iff B).mp he
  have hn := (map_ne_zero_iff e.sectionsEquiv e.sectionsEquiv.injective).mpr hs
  let := B.finiteDimensional_sections
  have hp := (finrank_pos_iff (R := ℂ)).mpr (nontrivial_of_ne _ _ hn)
  have ho : finrank ℂ B.sections = 1 := by omega
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hn).mp ho t
  refine ⟨c • e.hom,?_⟩
  rw [← hc]
  apply Subtype.ext
  funext x
  change (c * e.hom.val x) * s.val x = c * (e.hom.val x * s.val x)
  exact mul_assoc _ _ _

/-- A nontrivial torsion difference is impossible already when the
one power killing that difference has at most one section up to scale. -/
theorem subsingleton_of_torsion_difference_of_power_bound
    {n : ℕ} (hn : 0 < n) (hl : (L.power n).IsTrivial) (h : ¬ L.IsTrivial)
    (ht : t ≠ 0) (hb : finrank ℂ (B.power n).sections ≤ 1)
    (he : A.picardClass * L.picardClass = B.picardClass) : Subsingleton A.sections := by
  apply not_nontrivial_iff_subsingleton.mp
  intro hnt
  obtain ⟨s,hs⟩ := exists_ne (0 : A.sections)
  have he' : (A.power n).picardClass = (B.power n).picardClass := by
    have ht' := (L.power n).picardClass_eq_one_iff.mpr hl
    rw [picardClass_power] at ht'
    rw [picardClass_power,picardClass_power,← he,mul_zpow,ht',mul_one]
  have hd : DividesSection s t :=
    (dividesSection_pow_iff_of_dense (dense_nonzero hs) hn).mp
      (dividesSection_of_finrank_le_one_of_picardClass_eq (powSection_ne_zero hs n) _ hb he')
  obtain ⟨f,hf⟩ := hd
  obtain ⟨e⟩ := ((A.tensor L).picardClass_eq_iff B).mp ((A.picardClass_tensor L).trans he)
  have hf' : f ≠ 0 := by
    intro hf'
    apply ht
    rw [← hf,hf']
    apply Subtype.ext
    funext x
    exact zero_mul _
  have hv := (map_ne_zero_iff e.toHomLine.sectionsEquiv.symm
    e.toHomLine.sectionsEquiv.symm.injective).mpr hf'
  exact h ⟨_,IsTorsion.nowhere_zero (L := L) ⟨n,hn,hl⟩ hv⟩

end ComplexGeometry.LineCocycle
