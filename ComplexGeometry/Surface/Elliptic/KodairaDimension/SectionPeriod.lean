module

import ComplexGeometry.Surface.Elliptic.Canonical.GeometricOrder
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedKodaira
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Elliptic.Fibers
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLinePeriod
import ComplexGeometry.Surface.Elliptic.Canonical.BundleFormula
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDimension
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss

/-!
# Kodaira dimension and the section period in rational degree zero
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

/-- The sign of the rational degree decides the two strict cases.
In degree zero the order of the canonical bundle detects torsion. -/
theorem kodairaDimension_of_elliptic :
    kodairaDimension E X =
      if ellipticDegree hp hs < 0 then ⊥
      else if 0 < ellipticDegree hp hs then 1
      else if canonicalOrder E X ≠ 0 then 0 else ⊥ := by
  classical
  let : ConnectedSpace X := { toNonempty := hc.nonempty.to_type }
  obtain ⟨_,R,⟨ρ⟩,_,hdeg,_,_,_,_,hP⟩ := exists_elliptic_dual_formula hp (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg hm
  let L := R.homLine (canonicalLine ℂ B)
  let Q := multipleFiberCorrection hp hs
  have h : ∀ k : ℕ, plurigenus E X (1 * k) = finrank ℂ (roundedLine L Q k).sections := by
    intro k
    rw [one_mul]
    exact (hP k).2
  have he : ellipticDegree hp hs = rationalDegree Q L.degree :=
    congrArg (rationalDegree Q) hdeg.symm
  have ht : (clearedLine L Q).IsTorsion ↔ canonicalOrder E X ≠ 0 := by
    rw [elliptic_canonicalOrder hp e c hd hc hg hm hs ρ]
    exact clearedLine_isTorsion_iff_period_ne_zero L Q
  rw [kodairaDimension_of_roundedLine (by decide : 0 < (1 : ℕ)) L Q h,he]
  simp only [ht]

/-- In rational degree zero the order decides all plurigenera.
For a nontorsion line, only degree zero survives. -/
theorem plurigenus_of_ellipticDegree_zero (hz : ellipticDegree hp hs = 0) (k : ℕ) :
    plurigenus E X k = if canonicalOrder E X ∣ k then 1 else 0 := by
  obtain ⟨_,R,⟨ρ⟩,_,hdeg,_,_,_,_,hP⟩ := exists_elliptic_dual_formula hp (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg hm
  have h : rationalDegree (multipleFiberCorrection hp hs)
      (R.homLine (canonicalLine ℂ B)).degree = 0 := by
    rw [hdeg]
    exact hz
  rw [(hP k).2,elliptic_canonicalOrder hp e c hd hc hg hm hs ρ]
  exact finrank_roundedLine_of_zero _ _ k h

end ComplexGeometry
