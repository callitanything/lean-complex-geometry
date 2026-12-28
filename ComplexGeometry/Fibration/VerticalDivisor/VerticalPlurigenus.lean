module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalTwistSections
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorDivisor
public import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus

/-!
# Plurigenera from a base line and a vertical section

The canonical class decomposition is an explicit hypothesis. All
powers use the same section and the same fibre ratios.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {q : B → ℚ} (h : ∀ b, HasFibreRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  (k : ℕ)

include hK in
omit [IsManifold 𝓘(ℂ) ∞ B] [SecondCountableTopology M] [T1Space B] in
theorem canonical_power_picardClass_of_vertical :
    ((canonicalLine E M).power k).picardClass =
      (((A.power k).pullback hp).tensor (L.power k)).picardClass := by
  have he : (A.power k).pullback hp = (A.pullback hp).power k := rfl
  rw [he, picardClass_tensor, picardClass_power, picardClass_power, picardClass_power, hK, mul_zpow]

include e hconn hK in
theorem plurigenus_of_vertical :
    plurigenus E M k =
      Module.finrank ℂ ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).sections := by
  obtain ⟨j⟩ := (picardClass_eq_iff _ _).mp
    (canonical_power_picardClass_of_vertical hp A hK k)
  have hdiv : 0 ≤ floorDivisor ho hpr.isClosedMap hs h k :=
    floorDivisor_nonneg ho hpr.isClosedMap hs h k
  have hord : ∀ b, HasVerticalOrderAt hp (L.powSection u k) b
      (floorDivisor ho hpr.isClosedMap hs h k b).toNat :=
    hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k
  have hh := finrank_vertical_twist e hp ho hs hpr hconn hdiv hord (A.power k)
  unfold plurigenus
  rw [← canonicalLine_sections]
  exact j.finrank_eq.trans hh

end ComplexGeometry.LineCocycle
