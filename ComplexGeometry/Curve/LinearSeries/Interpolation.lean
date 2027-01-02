module

public import ComplexGeometry.Divisor.Jet.Curve
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
import ComplexGeometry.Curve.SerreDuality.Basic
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Simultaneous interpolation along an effective divisor

Riemann–Roch computes the rank for every degree. The uniform
surjectivity bound uses the vanishing of the dual term for the
line twisted by the negative of the divisor.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] {ι : Type*} (L : LineCocycle ℂ B ι)
  (D : Function.locallyFinsupp B ℤ)

/-- The dimension of the missing jet data is the excess of the dual sections. -/
theorem finrank_jetEvaluation (hD : 0 ≤ D) :
    (finrank ℂ (LinearMap.range (L.jetEvaluation D)) : ℤ) +
        finrank ℂ (((line D).homLine L).Hom (canonicalLine ℂ B)) =
      CurveDivisor.degree D + finrank ℂ (L.Hom (canonicalLine ℂ B)) := by
  let P := line D
  let a := canonicalSection D hD
  let H := P.homLine L
  let _ := L.finiteDimensional_sections
  have ha : a ≠ 0 := canonicalSection_ne_zero D hD
  have hi : Injective (applyToSection a L) := by
    intro f g hfg
    exact eq_hom_of_mapSections_eq (P.dense_nonzero ha) hfg
  have hr := (L.jetEvaluation D).finrank_range_add_finrank_ker
  rw [L.ker_jetEvaluation D hD, LinearMap.finrank_range_of_inj hi] at hr
  have hr' : (finrank ℂ (LinearMap.range (L.jetEvaluation D)) : ℤ) +
      finrank ℂ H.sections = finrank ℂ L.sections := by exact_mod_cast hr
  have hL := L.riemannRoch_dual
  have hH := H.riemannRoch_dual
  change (finrank ℂ (LinearMap.range (L.jetEvaluation D)) : ℤ) +
    finrank ℂ (H.Hom (canonicalLine ℂ B)) =
      CurveDivisor.degree D + finrank ℂ (L.Hom (canonicalLine ℂ B))
  have hd : H.degree = L.degree - CurveDivisor.degree D := by
    change (P.homLine L).degree = _
    rw [degree_homLine, degree_divisor]
  rw [hd] at hH
  omega

/-- Arbitrary prescribed derivatives at finitely many points in the nonspecial range. -/
theorem surjective_jetEvaluation_of_degree (hD : 0 ≤ D)
    (hd : 2 * (curveGenus B : ℤ) - 1 + CurveDivisor.degree D ≤ L.degree) :
    Surjective (L.jetEvaluation D) := by
  classical
  let H := (line D).homLine L
  have hdH : 2 * (curveGenus B : ℤ) - 2 < H.degree := by
    change 2 * (curveGenus B : ℤ) - 2 < ((line D).homLine L).degree
    rw [degree_homLine, degree_divisor]
    omega
  let _ : Subsingleton (H.cohomology 1) := H.subsingleton_cohomology_one_of_degree_gt hdH
  have hz : finrank ℂ (H.Hom (canonicalLine ℂ B)) = 0 := by
    rw [H.finrank_hom_canonicalLine]
    exact Module.finrank_zero_of_subsingleton
  have hr := L.finrank_jetEvaluation D hD
  change (finrank ℂ (LinearMap.range (L.jetEvaluation D)) : ℤ) +
      finrank ℂ (H.Hom (canonicalLine ℂ B)) = _ at hr
  rw [hz, Nat.cast_zero, add_zero] at hr
  have hnonneg : 0 ≤ CurveDivisor.degree D := CurveDivisor.degree_nonneg hD
  have hdL : 2 * (curveGenus B : ℤ) - 2 < L.degree := by omega
  let _ : Subsingleton (L.cohomology 1) := L.subsingleton_cohomology_one_of_degree_gt hdL
  have hzL : finrank ℂ (L.Hom (canonicalLine ℂ B)) = 0 := by
    rw [L.finrank_hom_canonicalLine]
    exact Module.finrank_zero_of_subsingleton
  rw [hzL, Nat.cast_zero, add_zero] at hr
  let _ : Fintype (JetIndex D) := Fintype.ofFinite _
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hc := card_jetIndex D hD
  have hdim : (finrank ℂ (JetIndex D → ℂ) : ℤ) = CurveDivisor.degree D := by
    simpa using hc
  omega

end ComplexGeometry.LineCocycle
