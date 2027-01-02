module

import ComplexGeometry.Curve.LinearSeries.WronskianQuotient
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
import ComplexGeometry.Curve.Degree.DegreeOneZero
import ComplexGeometry.Curve.Degree.SimpleZerosDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The two simple residues attached to a degree-zero line on a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι}
  [T2Space B] [ConnectedSpace B] [CompactSpace B]

theorem exists_pointSections_of_genus_zero (hg : curveGenus B = 0) (b c : B) :
    ∃ s t : (CurveDivisor.line (CurveDivisor.point b)).sections,
      IsPointSection s b ∧ IsPointSection t c := by
  let D := CurveDivisor.line (CurveDivisor.point b)
  have hd : D.degree = 1 := (CurveDivisor.isPointSection b).degree_eq_one
  have hr := D.finrank_of_degree_gt (by rw [hd,hg]; norm_num)
  have hl : 1 < finrank ℂ D.sections := by omega
  obtain ⟨t,ht,htc⟩ := exists_nonzero_vanishing_of_one_lt_finrank hl c
  exact ⟨_,t,CurveDivisor.isPointSection b,isPointSection_of_degree_one hd ht htc⟩

variable (hL : L.degree = 0) {w : (canonicalLine ℂ B).Hom L}
  (hw : ∀ x, w.val x = 0 → sectionDifferential w x 1 ≠ 0)

include hL hw

theorem two_zeros_of_simple {b : B} (hb : w.val b = 0) :
    curveGenus B = 0 ∧ ∃ c, b ≠ c ∧ {x | w.val x = 0} = {b,c} := by
  have hn := ne_zero_of_differential (hw b hb)
  have hd := degree_eq_ncard_of_simple hn hw
  rw [degree_homLine,hL,degree_canonicalLine] at hd
  have hp := (ncard_pos (((canonicalLine ℂ B).homLine L).finite_zeroSet hn)).mpr ⟨b,hb⟩
  have h₂ : {x | w.val x = 0}.ncard = 2 := by omega
  refine ⟨by omega,?_⟩
  obtain ⟨x,y,hxy,he⟩ := ncard_eq_two.mp h₂
  have hm : b ∈ ({x,y} : Set B) := he ▸ (show b ∈ {x | w.val x = 0} from hb)
  rcases mem_insert_iff.mp hm with h|h
  · subst b
    exact ⟨y,hxy,he⟩
  · have hv : b = y := h
    subst b
    exact ⟨x,hxy.symm,he.trans (Set.pair_comm _ _)⟩

/-- The two simple poles of the differential obtained by dividing a section
by a canonical line map into a degree-zero line have opposite residues. -/
theorem two_point_residues (t : L.sections) {b c : B} (hb : w.val b = 0)
    (hc : w.val c = 0) (hn : b ≠ c) :
    t.val b / sectionDifferential w b 1 + t.val c / sectionDifferential w c 1 = 0 := by
  obtain ⟨s,r,hs,hr⟩ := exists_pointSections_of_genus_zero
    (two_zeros_of_simple hL hw hb).1 b c
  obtain ⟨u,hu,hv⟩ := exists_wronskian_quotient hs hr hn w hb hc
  have he := cross_values_of_degree_zero hL t u b c
  rw [hu,hv] at he
  field_simp [hw b hb,hw c hc]
  linear_combination -he

end LineCocycle

end ComplexGeometry
