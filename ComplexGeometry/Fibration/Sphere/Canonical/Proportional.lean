module

import ComplexGeometry.Fibration.Evaluation.Floor.RemainderCriterion
import ComplexGeometry.Fibration.Sphere.Canonical.Torsion
import ComplexGeometry.Fibration.Sphere.Canonical.Order
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Proportional component weights and the exact canonical order
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle
open scoped Classical

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → RiemannSphere} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {q : RiemannSphere → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ RiemannSphere ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  {d : ℤ} (hA : A.picardClass = hyperplane.picardClass ^ d)
  (hd : rationalDegree (ratioDivisor ho hc hs h) d = 0)

include hK hA hd in
theorem isTorsion_canonical_iff_proportional [CompactSpace M] [ConnectedSpace M] :
    (canonicalLine E M).IsTorsion ↔ ∀ b, HasProportionalFiberAt hp u b (q b) := by
  exact (isTorsion_canonical_iff_remainder_nowhere_zero ho hc hs h A hK hA hd).trans
    (floorRemainder_commonDenominator_iff ho hc hs h)

end ComplexGeometry.RiemannSphere

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle
open scoped Classical

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → RiemannSphere}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ RiemannSphere} {b : RiemannSphere}
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {q : RiemannSphere → ℚ} (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ RiemannSphere ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  {d : ℤ} (hA : A.picardClass = hyperplane.picardClass ^ d)
  (k : ℕ)

variable [ConnectedSpace M]

include hconn hK hA in
theorem canonicalOrder_eq_ite_of_zero_degree (hd : rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d = 0) :
    canonicalOrder E M =
      if ∀ b, HasProportionalFiberAt hp u b (q b)
      then commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) else 0 := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  by_cases hp' : ∀ b, HasProportionalFiberAt hp u b (q b)
  · have ht := (isTorsion_canonical_iff_proportional ho hpr.isClosedMap hs h A hK hA hd).mpr hp'
    simp only [hp', forall_const, ↓reduceIte]
    exact canonicalOrder_of_zero_degree hp ho hs hpr hconn h A hK hA hd ht
  · have ht : ¬ (canonicalLine E M).IsTorsion := fun htor ↦ hp'
      ((isTorsion_canonical_iff_proportional ho hpr.isClosedMap hs h A hK hA hd).mp htor)
    have hz : ¬ 0 < canonicalOrder E M := fun hpos ↦ ht ((isTorsion_canonicalLine_iff E M).mpr hpos)
    simp only [hp', ↓reduceIte]
    omega

end ComplexGeometry.RiemannSphere
