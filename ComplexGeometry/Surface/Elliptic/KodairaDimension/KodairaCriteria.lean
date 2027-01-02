module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.SectionPeriod
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Fibration.Canonical.CanonicalFiberFormula

/-!
# The zero and positive cases for a relatively minimal elliptic fibration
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

/-- For a relatively minimal elliptic fibration, Kodaira dimension zero
is equivalent to torsion of the canonical line. -/
theorem kodairaDimension_eq_zero_iff_elliptic :
    kodairaDimension E X = 0 ↔ (canonicalLine E X).IsTorsion := by
  have hs' : Surjective p := surjective_of_nonempty_regularFiber hp hp.continuous.isProperMap hd hc.nonempty
  rw [isTorsion_canonicalLine_iff]
  constructor
  · intro h
    by_contra! hn
    have hz := Nat.eq_zero_of_le_zero hn
    rw [kodairaDimension_of_elliptic hp e c hd hc hg hm hs',hz] at h
    split_ifs at h <;> simp_all only [ne_eq,not_true_eq_false,WithBot.bot_ne_zero,one_ne_zero]
  · intro hn
    let : ConnectedSpace X := { toNonempty := hc.nonempty.to_type }
    apply kodairaDimension_eq_zero_of_torsion E X hn
    exact (mem_trivialDegrees_iff_order_dvd E X _).mpr dvd_rfl

theorem kodairaDimension_eq_one_iff_elliptic :
    kodairaDimension E X = 1 ↔ 0 < ellipticDegree hp hs := by
  rw [kodairaDimension_of_elliptic hp e c hd hc hg hm hs]
  by_cases h : ellipticDegree hp hs < 0
  · simp [h,not_lt_of_ge h.le]
  · by_cases h' : 0 < ellipticDegree hp hs
    · simp [h,h']
    · simp only [h,h',↓reduceIte]
      split <;> simp

theorem ellipticDegree_eq_zero_of_kodairaDimension_zero (h : kodairaDimension E X = 0) :
    ellipticDegree hp hs = 0 := by
  rw [kodairaDimension_of_elliptic hp e c hd hc hg hm hs] at h
  rcases lt_trichotomy (ellipticDegree hp hs) 0 with hn|he|hp'
  · simp [hn] at h
  · exact he
  · simp [hp',not_lt_of_ge hp'.le] at h

end ComplexGeometry
