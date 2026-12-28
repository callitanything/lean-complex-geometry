module

public import ComplexGeometry.Fibration.Sphere.Canonical.Period
public import ComplexGeometry.Manifold.Canonical.Ring.Growth

/-!
# Kodaira dimension in the positive-degree case

The upper bound uses the canonical ring, including nonhomogeneous
elements. A single sufficiently divisible power gives the lower bound.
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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ RiemannSphere} {b : RiemannSphere}
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {q : RiemannSphere → ℚ} (h : ∀ b, HasFibreRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ RiemannSphere ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  {d : ℤ} (hA : A.picardClass = hyperplane.picardClass ^ d)
  (k : ℕ)

variable [T2Space M] [ConnectedSpace M]

include e ho hs hpr hconn h hK hA

omit [ConnectedSpace M] in
theorem kodairaDimension_le_one :
    kodairaDimension E M ≤ 1 := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  apply kodairaDimension_le_of_plurigenus_bound 1
    (⌈rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d⌉₊ + 1)
  intro m
  simpa using plurigenus_le_linear e hp ho hs hpr hconn h A hK hA m

theorem kodairaDimension_of_positive_degree (hd : 0 < rationalDegree (ratioDivisor ho hpr.isClosedMap hs h) d) :
    kodairaDimension E M = 1 := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  have hpos : 0 < kodairaDimension E M := by
    apply (kodairaDimension_pos_iff E M).mpr
    exact ⟨commonDenominator (ratioDivisor ho hpr.isClosedMap hs h),
      commonDenominator_pos _,
      plurigenus_gt_one_of_positive_degree e hp ho hs hpr hconn h A hK hA hd⟩
  apply le_antisymm (kodairaDimension_le_one e hp ho hs hpr hconn h A hK hA)
  cases he : kodairaDimension E M with
  | bot => simp [he] at hpos
  | coe z =>
      change (↑(1 : ℕ∞) : WithBot ℕ∞) ≤ ↑z
      apply WithBot.coe_le_coe.mpr
      apply Order.one_le_iff_pos.mpr
      simpa [he] using hpos

end ComplexGeometry.RiemannSphere
