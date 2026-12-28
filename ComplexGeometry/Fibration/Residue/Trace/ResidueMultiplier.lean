module

public import ComplexGeometry.LineBundle.Tensor.Adjoint
public import ComplexGeometry.Fibration.Residue.Trace.ResidueAdjunction
public import ComplexGeometry.Curve.Germ.VanishingOrder

/-!
# The horizontal residue as a multiplier on a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable (η : (canonicalLine E M).sections)

/-- Adjunction written as a line of multipliers, with the sign
placing the transverse direction first. -/
def residueMultiplierIso :
    ((canonicalLine E M).pullback hj).Iso ((L.pullback hj).homLine (canonicalLine ℂ D)) := by
  let φ := (((L.pullback hj).tensorComm ((canonicalLine E M).pullback hj)).trans
    ((normalProjectionOfSection s hj hz e hdj hds).adjunction e hj hdj)).toHomLine
  exact ⟨-φ.hom, fun x ↦ neg_ne_zero.mpr (φ.ne_zero x)⟩

theorem residueMultiplierIso_apply (y : D) :
    (residueMultiplierIso e s hj hz hdj hds).hom.val y =
      -normalDeterminant e (modelDifferential ℂ E j y) (sectionDifferential s (j y)) := by
  unfold residueMultiplierIso
  simp only [Submodule.coe_neg, Pi.neg_apply, Iso.toHomLine_apply, Iso.trans_hom_apply]
  change -(_ * (1 : ℂ)) = _
  rw [mul_one]
  rfl

def residueMultiplier : (L.pullback hj).Hom (canonicalLine ℂ D) :=
  (residueMultiplierIso e s hj hz hdj hds).sectionsEquiv
    ((canonicalLine E M).pullbackSections hj η)

theorem residueMultiplier_apply (y : D) :
    (residueMultiplier e s hj hz hdj hds η).val y =
      -normalDeterminant e (modelDifferential ℂ E j y) (sectionDifferential s (j y)) *
        η.val (j y) := by
  rw [residueMultiplier, Iso.sectionsEquiv_apply, residueMultiplierIso_apply]
  rfl

theorem residueMultiplier_vanishingOrder (y : D) :
    ((L.pullback hj).homLine (canonicalLine ℂ D)).vanishingOrder
      (residueMultiplier e s hj hz hdj hds η) y =
    ((canonicalLine E M).pullback hj).vanishingOrder
      ((canonicalLine E M).pullbackSections hj η) y :=
  (residueMultiplierIso e s hj hz hdj hds).vanishingOrder_eq _ _

end LineCocycle

end ComplexGeometry
