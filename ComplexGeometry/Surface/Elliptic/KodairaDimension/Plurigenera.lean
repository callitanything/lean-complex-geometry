module

public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
import ComplexGeometry.Curve.RiemannRoch.SectionBounds
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineBounds
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineDegree
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Elliptic.Canonical.BundleFormula
import ComplexGeometry.Surface.Elliptic.Canonical.GeometricOrder

/-!
# Plurigenus bounds and genus zero bases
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

/-- Numerical bounds in every degree, with the canonical correction
rounded at each multiple fiber before summation. -/
theorem plurigenus_bounds_of_elliptic (k : ℕ) :
    let d := 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X
    let n := roundedDegree (multipleFiberCorrection hp hs) d k
    (n + 1 - curveGenus B).toNat ≤ plurigenus E X k ∧
      plurigenus E X k ≤ (n + 1).toNat := by
  obtain ⟨_,R,_,_,hdeg,_,_,_,_,hP⟩ := exists_elliptic_dual_formula hp (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg hm
  have h := finrank_roundedLine_bounds (R.homLine (canonicalLine ℂ B))
    (multipleFiberCorrection hp hs) k
  rw [hdeg,← (hP k).2] at h
  exact h

theorem plurigenus_of_elliptic_genus_zero (hb : curveGenus B = 0) (k : ℕ) :
    plurigenus E X k =
      (roundedDegree (multipleFiberCorrection hp hs) (structureEulerChar E X - 2) k + 1).toNat := by
  have h := plurigenus_bounds_of_elliptic hp e c hd hc hg hm hs k
  have hd : 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X =
      structureEulerChar E X - 2 := by rw [hb]; ring
  dsimp only at h
  rw [hd,hb,Nat.cast_zero,sub_zero] at h
  exact h.2.antisymm h.1

/-- On a genus zero base, the cleared degree-zero line is trivial. -/
theorem canonicalOrder_of_elliptic_genus_zero
    (hb : curveGenus B = 0) (hz : ellipticDegree hp hs = 0) :
    canonicalOrder E X = commonDenominator (multipleFiberCorrection hp hs) := by
  obtain ⟨_,R,⟨ρ⟩,_,hdeg,_⟩ := exists_elliptic_dual_formula hp (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg hm
  let L := R.homLine (canonicalLine ℂ B)
  let Q := multipleFiberCorrection hp hs
  have h : rationalDegree Q L.degree = 0 :=
    (congrArg (rationalDegree Q) hdeg).trans hz
  have ht : (clearedLine L Q).IsTrivial :=
    (isTrivial_iff_degree_eq_zero_of_genus_zero hb).mpr ((degree_clearedLine_zero_iff L Q).mpr h)
  rw [elliptic_canonicalOrder hp e c hd hc hg hm hs ρ,
    (isTrivial_iff_orderOf_eq_one _).mp ht,mul_one]

end ComplexGeometry
