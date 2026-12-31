module

public import ComplexGeometry.Curve.SerreDuality.Naturality

/-!
# The residue trace of principal parts

Let the canonical line be the line of a divisor. The residue trace of the class of a
family of principal parts is the sum of its residues against the differential given by
the identity of the canonical line.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold
open scoped ContDiff Manifold
open TauCeti.RiemannSurface ComplexGeometry.CurveDivisor

namespace ComplexGeometry.LineCocycle

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [T2Space M] [CompactSpace M]
  (D : Function.locallyFinsupp M ℤ) (i : (CurveDivisor.line D).Iso (canonicalLine ℂ M))

/-- The differential given by the identity of the canonical line. -/
def identitySection : differentialSections (-toWeil D) ⊤ :=
  (differentialSectionsEquivHomOfIso D i).symm (Hom.identity _)

/-- Its coefficient outside the divisor. -/
theorem oneFormCoefficients_identitySection {x : M} (hx : D x = 0) :
    oneFormCoefficients M (differentialSections.toOneForm (-toWeil D) (identitySection D i)) x =
      i.hom.val x := by
  have h := differentialSectionsEquivHomOfIso_apply D i (identitySection D i) hx
  rw [identitySection,LinearEquiv.apply_symm_apply] at h
  exact ((div_eq_one_iff_eq (i.ne_zero x)).mp h.symm)

variable [ConnectedSpace M]

/-- The residue trace of the class of a family of principal parts. -/
theorem serreTrace_mittagLeffler (μ : PrincipalParts (toWeil D)) :
    serreTrace M (divisorCechEquivOfIso D i 1 (mittagLefflerConnecting (toWeil D) μ)) =
      PrincipalParts.residuePairing (toWeil D) μ (identitySection D i) := by
  have h₁ := serreDuality_eq_of_iso D i
  have h₂ := serreDualityOfIso_apply D i (identitySection D i) (mittagLefflerConnecting (toWeil D) μ)
  rw [identitySection,LinearEquiv.apply_symm_apply] at h₂
  change (canonicalLine ℂ M).serreDuality (Hom.identity _) _ = _
  rw [h₁]
  exact h₂.trans (LinearMap.congr_fun (serreDualityPairing_mittagLefflerConnecting (toWeil D) μ) _)

end ComplexGeometry.LineCocycle
