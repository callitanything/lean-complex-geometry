module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.PositiveDegree
import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRationalTwist
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberValues
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Elliptic.Canonical.GeometricOrder
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# Kodaira dimension over a base of positive genus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)
  (hs : Surjective p)

include hc hg hm

/-- A numerical test for Kodaira dimension one over a curve of
positive genus. No condition on analytic local triviality is used. -/
theorem kodairaDimension_eq_one_iff_elliptic_of_pos_genus
    (hb : 0 < curveGenus B) (hχ : 0 ≤ structureEulerChar E X) :
    kodairaDimension E X = 1 ↔ 2 ≤ curveGenus B ∨ 0 < structureEulerChar E X ∨
      (multipleFiberValues hp hs).Nonempty := by
  have h : 2 ≤ 2 * (curveGenus B : ℤ) + structureEulerChar E X := by omega
  rw [kodairaDimension_eq_one_iff_elliptic hp e c hd hc hg hm hs,
    ellipticDegree_pos_iff_of_two_le hp hs h,← or_assoc]
  exact or_congr (by omega) Iff.rfl

variable {ι : Type*} {R : LineCocycle ℂ B ι} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include ρ

/-- With genus one on the base and no multiple fibers, the only
contribution to the order comes from the first image line. -/
theorem LineCocycle.canonicalOrder_of_elliptic_base_no_multiples
    (hb : curveGenus B = 1) (hu : multipleFiberValues hp hs = ∅) :
    canonicalOrder E X = orderOf R.picardClass := by
  have hQ : multipleFiberCorrection hp hs = 0 := by
    ext b
    have hn : b ∉ multipleFiberValues hp hs := by simp [hu]
    rw [← multipleFiberCorrection_support] at hn
    exact not_not.mp hn
  have ht := (picardClass_eq_one_iff _).mpr ((isTrivial_canonicalLine_iff_genus_eq_one B).mpr hb)
  rw [elliptic_canonicalOrder hp e c hd hc hg hm hs ρ,hQ,commonDenominator_zero,one_mul,
    picardClass_clearedLine_zero,homLine,picardClass_tensor,picardClass_dual,ht,mul_one,orderOf_inv]

/-- In the remaining degree-zero case torsion of the first image line
is precisely the additional assertion required for dimension zero. -/
theorem LineCocycle.kodairaDimension_eq_zero_iff_elliptic_of_pos_genus
    (hb : 0 < curveGenus B) (hχ : 0 ≤ structureEulerChar E X) :
    kodairaDimension E X = 0 ↔ curveGenus B = 1 ∧ structureEulerChar E X = 0 ∧
      multipleFiberValues hp hs = ∅ ∧ R.IsTorsion := by
  have ht (hg' : curveGenus B = 1) (hu : multipleFiberValues hp hs = ∅) :
      kodairaDimension E X = 0 ↔ R.IsTorsion := by
    rw [kodairaDimension_eq_zero_iff_elliptic hp e c hd hc hg hm,isTorsion_canonicalLine_iff,
      canonicalOrder_of_elliptic_base_no_multiples hp e c hd hc hg hm hs ρ hg' hu,
      isTorsion_iff_isOfFinOrder,orderOf_pos_iff]
  constructor
  · intro hk
    have hn : kodairaDimension E X ≠ 1 := by simp [hk]
    rw [ne_eq,kodairaDimension_eq_one_iff_elliptic_of_pos_genus hp e c hd hc hg hm hs hb hχ,
      not_or,not_or,Set.not_nonempty_iff_eq_empty] at hn
    obtain ⟨hg₀,hχ₀,hu⟩ := hn
    have hg' : curveGenus B = 1 := by omega
    exact ⟨hg',by omega,hu,(ht hg' hu).mp hk⟩
  · rintro ⟨hg',_,hu,hr⟩
    exact (ht hg' hu).mpr hr

end ComplexGeometry
