module

import ComplexGeometry.Fibration.Sphere.Canonical.Plurigenus
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDimension
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# Vanishing and periods for a fibration over the projective line
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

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

include hconn hK hA

theorem plurigenus_of_negative_degree (hd : rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d < 0)
    (hk : 0 < k) : plurigenus E M k = 0 := by
  rw [plurigenus_eq_roundedDegree hp ho hs hpr hconn h A hK hA k]
  exact roundedDimension_of_neg _ _ _ hd hk

theorem plurigenus_of_zero_degree (hd : rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d = 0) :
    plurigenus E M k = if commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) ∣ k then 1 else 0 := by
  rw [plurigenus_eq_roundedDegree hp ho hs hpr hconn h A hK hA k]
  exact roundedDimension_of_zero _ _ _ hd

theorem plurigenus_gt_one_of_positive_degree (hd : 0 < rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d) :
    1 < plurigenus E M (commonDenominator (ratioDivisor ho hpr.isClosedMap hs h)) := by
  rw [plurigenus_eq_roundedDegree hp ho hs hpr hconn h A hK hA]
  exact one_lt_roundedDimension_of_pos _ _ hd

theorem plurigenus_le_linear :
    plurigenus E M k ≤ (⌈rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d⌉₊ + 1) * (k + 1) := by
  rw [plurigenus_eq_roundedDegree hp ho hs hpr hconn h A hK hA k]
  exact roundedDimension_le _ _ _

variable [T2Space M] [ConnectedSpace M]

theorem kodairaDimension_of_negative_degree (hd : rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d < 0) :
    kodairaDimension E M = ⊥ := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  apply (kodairaDimension_eq_bot_iff E M).mpr
  intro m hm
  exact plurigenus_of_negative_degree hp ho hs hpr hconn h A hK hA m hd hm

theorem kodairaDimension_of_zero_degree (hd : rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d = 0) :
    kodairaDimension E M = 0 := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  apply (kodairaDimension_eq_zero_iff E M).mpr
  constructor
  · intro m hm
    rw [plurigenus_of_zero_degree hp ho hs hpr hconn h A hK hA m hd]
    split <;> omega
  · refine ⟨commonDenominator (ratioDivisor ho hpr.isClosedMap hs h),
      commonDenominator_pos _, ?_⟩
    rw [plurigenus_of_zero_degree hp ho hs hpr hconn h A hK hA _ hd]
    simp

end ComplexGeometry.RiemannSphere
