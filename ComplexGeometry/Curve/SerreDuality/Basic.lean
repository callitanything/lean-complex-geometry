module

public import ComplexGeometry.Curve.Divisor.DivisorCech
public import ComplexGeometry.Curve.Divisor.Dual.DivisorDualEquiv
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

/-!
# Serre duality for holomorphic lines on a compact connected curve

The linear equivalence is normalized by the residue pairing. The
comparison uses the first derived sheaf cohomology of the line and
genuine holomorphic maps into the determinant line.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] {ι : Type*} {L : LineCocycle ℂ B ι}

/-- Serre duality via a specified divisor presentation and the residue pairing. -/
def serreDualityOfIso (D : Function.locallyFinsupp B ℤ) (e : (line D).Iso L) :
    L.Hom (canonicalLine ℂ B) ≃ₗ[ℂ] Module.Dual ℂ (L.cohomology 1) := by
  exact ((differentialSectionsEquivHomOfIso D e).symm.trans
    (TauCeti.RiemannSurface.serreDualityEquiv (toWeil D))).trans
      (divisorCechEquivOfIso D e 1).symm.dualMap

open TauCeti.RiemannSurface in
theorem serreDualityOfIso_apply (D : Function.locallyFinsupp B ℤ) (e : (line D).Iso L)
    (η : differentialSections (-toWeil D) ⊤) (ξ : divisorCechCohomology (toWeil D) 1) :
    serreDualityOfIso D e (differentialSectionsEquivHomOfIso D e η)
        (divisorCechEquivOfIso D e 1 ξ) = serreDualityPairing (toWeil D) ξ η := by
  simp only [serreDualityOfIso, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, serreDualityEquiv_apply, serreDualityMap_apply]

variable (L)

/-- Serre duality on a compact connected Hausdorff curve, from homomorphisms of `L` to the canonical
line to the dual of `H^1(L)`. A homomorphism `a` sends a class to the residue trace of its image
under `a`, by `serreDuality_apply`. The construction chooses a divisor presentation of `L`, and the
result does not depend on it, by `serreDuality_eq_of_iso`. -/
def serreDuality : L.Hom (canonicalLine ℂ B) ≃ₗ[ℂ] Module.Dual ℂ (L.cohomology 1) := by
  let D := L.exists_divisor.choose
  let e : (line D).Iso L := Classical.choice
    ((picardClass_eq_iff _ _).mp L.exists_divisor.choose_spec)
  exact serreDualityOfIso D e

theorem exists_serreDualityOfIso :
    ∃ (D : Function.locallyFinsupp B ℤ) (e : (line D).Iso L),
      L.serreDuality = serreDualityOfIso D e := by
  let D := L.exists_divisor.choose
  let e : (line D).Iso L := Classical.choice
    ((picardClass_eq_iff _ _).mp L.exists_divisor.choose_spec)
  exact ⟨D, e, rfl⟩

theorem finrank_hom_canonicalLine :
    finrank ℂ (L.Hom (canonicalLine ℂ B)) = finrank ℂ (L.cohomology 1) := by
  exact L.serreDuality.finrank_eq.trans (Subspace.dual_finrank_eq (K := ℂ))

/-- Classical Riemann–Roch in terms of the line and its Serre dual. -/
theorem riemannRoch_dual :
    (finrank ℂ L.sections : ℤ) - finrank ℂ (L.Hom (canonicalLine ℂ B)) =
      L.degree + 1 - curveGenus B := by
  rw [L.finrank_hom_canonicalLine]
  exact L.riemannRoch

end ComplexGeometry.LineCocycle
