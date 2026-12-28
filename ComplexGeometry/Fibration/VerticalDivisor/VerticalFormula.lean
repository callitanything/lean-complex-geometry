module

public import ComplexGeometry.Fibration.Evaluation.Floor.FloorDivisor
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalSections

/-!
# The direct image formula for powers of a vertical section

The input at each fibre is either nonvanishing or a finite component
presentation. One family of ratios gives all the direct images.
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
  [T1Space B] {q : B → ℚ} (h : ∀ b, HasFibreRatioAt hp u b (q b)) (k : ℕ)

/-- The line of the integral part of the scaled ratios. -/
def floorDirectImageIso :
    (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k)).moduleSheaf ≅
      (holomorphicPushforward hp).obj (L.power k).moduleSheaf :=
  verticalDirectImageIso e hp ho hs hpr hconn
    (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
    (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k)

theorem floorDirectImageIso_hom_canonicalSection (U : Opens B) :
    (show (L.power k).sectionsOn (fibreTube hp.continuous U) from
      (floorDirectImageIso e hp ho hs hpr hconn h k).hom.val.app (op U)
        ((CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k)).toOpen U
          (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hpr.isClosedMap hs h k)))) =
      (L.power k).toOpen (fibreTube hp.continuous U) (L.powSection u k) := by
  exact verticalDirectImageIso_hom_canonicalSection e hp ho hs hpr hconn
    (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
    (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k) U

/-- Global comparison with no finiteness assumption. -/
def floorSectionsEquiv :
    (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k)).sections ≃ₗ[ℂ] (L.power k).sections :=
  verticalSectionsEquiv e hp ho hs hpr hconn
    (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
    (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k)

include e hconn in
theorem finrank_floor_sections :
    Module.finrank ℂ (L.power k).sections =
      Module.finrank ℂ (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k)).sections := by
  exact (floorSectionsEquiv e hp ho hs hpr hconn h k).finrank_eq.symm

end ComplexGeometry.LineCocycle
