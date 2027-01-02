module

public import ComplexGeometry.Surface.Fibration.DirectImage.PullbackLeray
public import ComplexGeometry.Divisor.Residual.ResidualTensor
public import ComplexGeometry.Curve.SerreDuality.Basic
public import Mathlib.RingTheory.PicardGroup

/-!
# Duals of second cohomology of pullbacks from a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] [CompactSpace B] [ConnectedSpace B]

open Module LineCocycle

variable {κ ι : Type*} (L : LineCocycle ℂ B ι) {R : LineCocycle ℂ B κ}
  (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : finrank ℂ E = 2)

/-- Duality on the base curve, transported by the pullback comparison. -/
def LineCocycle.secondPullbackDual :
    L.Hom (R.homLine (canonicalLine ℂ B)) ≃ₗ[ℂ] Dual ℂ ((L.pullback hp).cohomology 2) :=
  ((residualIso R L (canonicalLine ℂ B)).sectionsEquivComplex.trans
    (R.tensor L).serreDuality).trans (L.secondPullbackEquiv hp φ hpr hc d).dualMap

theorem LineCocycle.secondPullbackDual_apply (a : L.Hom (R.homLine (canonicalLine ℂ B)))
    (ξ : (L.pullback hp).cohomology 2) :
    L.secondPullbackDual hp φ hpr hc d a ξ =
      (R.tensor L).serreDuality ((residualIso R L (canonicalLine ℂ B)).sectionsEquiv a)
        (L.secondPullbackEquiv hp φ hpr hc d ξ) := rfl

include φ hpr hc d

theorem LineCocycle.finrank_secondPullback :
    finrank ℂ ((L.pullback hp).cohomology 2) = finrank ℂ (L.Hom (R.homLine (canonicalLine ℂ B))) :=
  (L.secondPullbackEquiv hp φ hpr hc d).finrank_eq.trans
    ((R.tensor L).finrank_hom_canonicalLine.symm.trans
      (residualIso R L (canonicalLine ℂ B)).sectionsEquivComplex.finrank_eq.symm)

theorem LineCocycle.nontrivial_secondPullback_iff :
    Nontrivial ((L.pullback hp).cohomology 2) ↔ Nontrivial (L.Hom (R.homLine (canonicalLine ℂ B))) :=
  ((L.secondPullbackDual hp φ hpr hc d).toEquiv.nontrivial_congr.trans
    (Module.nontrivial_dual_iff ℂ)).symm

end ComplexGeometry
