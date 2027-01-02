module

import ComplexGeometry.Curve.SerreDuality.Basic
import ComplexGeometry.Curve.Degree.NonpositiveDegree
import ComplexGeometry.Sheaf.Coherent.CartanSerre
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact

/-!
# Canonical degree and vanishing on compact connected curves

The canonical line is torsion precisely in genus one, where its
order is one. First cohomology vanishes in every degree strictly
above the degree of the canonical line.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B]

theorem degree_canonicalLine :
    (canonicalLine ℂ B).degree = 2 * (curveGenus B : ℤ) - 2 := by
  have hK : finrank ℂ (canonicalLine ℂ B).sections = curveGenus B := by
    have he := (canonicalLine ℂ B).sectionsEquivHom.finrank_eq
    have hd := (trivial ℂ B).finrank_hom_canonicalLine
    exact he.trans hd
  have ht : ((canonicalLine ℂ B).homLine (canonicalLine ℂ B)).IsTrivial :=
    isTrivial_homLine_iff.mpr ⟨Iso.refl _⟩
  have hh : finrank ℂ ((canonicalLine ℂ B).Hom (canonicalLine ℂ B)) = 1 := ht.finrank_eq_one
  have hr := (canonicalLine ℂ B).riemannRoch_dual
  rw [hK, hh] at hr
  omega

theorem finrank_canonicalLine :
    finrank ℂ (canonicalLine ℂ B).sections = curveGenus B := by
  exact (canonicalLine ℂ B).sectionsEquivHom.finrank_eq.trans
    (trivial ℂ B).finrank_hom_canonicalLine

theorem isTrivial_canonicalLine_iff_genus_eq_one :
    (canonicalLine ℂ B).IsTrivial ↔ curveGenus B = 1 := by
  constructor
  · intro ht
    have hd := ht.degree_eq_zero
    rw [degree_canonicalLine] at hd
    omega
  · intro hg
    have hd : (canonicalLine ℂ B).degree = 0 := by rw [degree_canonicalLine, hg]; norm_num
    have hn : 0 < finrank ℂ (canonicalLine ℂ B).sections := by rw [finrank_canonicalLine, hg]; decide
    let _ := Module.nontrivial_of_finrank_pos hn
    obtain ⟨s, hs⟩ := exists_ne (0 : (canonicalLine ℂ B).sections)
    exact isTrivial_of_degree_zero hd hs

theorem canonicalOrder_curve :
    canonicalOrder ℂ B = if curveGenus B = 1 then 1 else 0 := by
  classical
  by_cases hg : curveGenus B = 1
  · simp only [hg, ite_true]
    rw [← orderOf_canonicalLine ℂ B, ← (canonicalLine ℂ B).isTrivial_iff_orderOf_eq_one]
    exact (isTrivial_canonicalLine_iff_genus_eq_one B).mpr hg
  · simp only [hg, ite_false]
    apply Nat.eq_zero_of_not_pos
    intro hp
    have ht := (isTorsion_canonicalLine_iff ℂ B).mpr hp
    have hd := ht.degree_eq_zero
    rw [degree_canonicalLine] at hd
    apply hg
    omega

variable {B} {ι : Type*} (L : LineCocycle ℂ B ι)

theorem subsingleton_cohomology_one_of_degree_gt (hd : 2 * (curveGenus B : ℤ) - 2 < L.degree) :
    Subsingleton (L.cohomology 1) := by
  let _ : FiniteDimensional ℂ (L.cohomology 1) := L.finiteDimensional_cohomology 1
  apply (Module.finrank_zero_iff (R := ℂ)).mp
  rw [← L.finrank_hom_canonicalLine]
  apply finrank_eq_zero_of_degree_neg
  rw [degree_homLine, degree_canonicalLine]
  omega

theorem finrank_of_degree_gt (hd : 2 * (curveGenus B : ℤ) - 2 < L.degree) :
    (finrank ℂ L.sections : ℤ) = L.degree + 1 - curveGenus B := by
  let _ : Subsingleton (L.cohomology 1) := L.subsingleton_cohomology_one_of_degree_gt hd
  have hz : finrank ℂ (L.cohomology 1) = 0 := Module.finrank_zero_of_subsingleton
  have hr := L.riemannRoch
  rw [hz] at hr
  simpa using hr

/-- Kodaira vanishing in dimension one, with positivity measured by degree. -/
theorem kodairaVanishing_curve (hd : 0 < L.degree) :
    Subsingleton (((canonicalLine ℂ B).tensor L).cohomology 1) := by
  apply subsingleton_cohomology_one_of_degree_gt
  rw [degree_tensor, degree_canonicalLine]
  omega

end ComplexGeometry.LineCocycle
