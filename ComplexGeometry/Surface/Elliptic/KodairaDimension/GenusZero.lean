module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.Plurigenera
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
import ComplexGeometry.Surface.Elliptic.KodairaDimension.SectionPeriod
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator
import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDivisor

/-!
# Kodaira dimension over a genus zero base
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

/-- For a genus zero base the sign of the rational degree suffices. -/
theorem kodairaDimension_of_elliptic_genus_zero (hb : curveGenus B = 0) :
    kodairaDimension E X =
      if ellipticDegree hp hs < 0 then ⊥ else if 0 < ellipticDegree hp hs then 1 else 0 := by
  rw [kodairaDimension_of_elliptic hp e c hd hc hg hm hs]
  by_cases hn : ellipticDegree hp hs < 0
  · simp [hn]
  by_cases ht : 0 < ellipticDegree hp hs
  · simp [ht]
  have hz := le_antisymm (not_lt.mp ht) (not_lt.mp hn)
  have ho : canonicalOrder E X ≠ 0 := by
    rw [canonicalOrder_of_elliptic_genus_zero hp e c hd hc hg hm hs hb hz]
    exact (commonDenominator_pos _).ne'
  simp [ho]

open scoped Classical in
theorem plurigenus_of_elliptic_genus_zero_of_degree_zero
    (hb : curveGenus B = 0) (hz : ellipticDegree hp hs = 0) (k : ℕ) :
    plurigenus E X k = if ∀ b, fiberMultiplicity hp hs b ∣ k then 1 else 0 := by
  rw [plurigenus_of_ellipticDegree_zero hp e c hd hc hg hm hs hz,
    canonicalOrder_of_elliptic_genus_zero hp e c hd hc hg hm hs hb hz]
  simp only [commonDenominator_multipleFiberCorrection_dvd_iff]

end ComplexGeometry
