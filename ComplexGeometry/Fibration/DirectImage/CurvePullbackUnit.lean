module

public import ComplexGeometry.Sheaf.DirectImage.Curve.CurveUnitImage
public import ComplexGeometry.Curve.LinearSeries.Pullback
public import ComplexGeometry.LineBundle.Modification.HartogsUnit

/-!
# Pullback of a line followed by direct image over a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [SigmaCompactSpace B] [Nontrivial B] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))
  {ι : Type*} (L : LineCocycle ℂ B ι)

include hs hpr hc in
/-- Pullback on sections gives the isomorphism of the line with the
direct image of its pullback, also across singular values. -/
theorem LineCocycle.isIso_pullbackUnit_of_curve : IsIso (L.pullbackUnit hp) := by
  let : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
      E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology X := secondCountable_of_properMap E hpr
  have hdim : 1 ≤ Module.finrank ℂ E := by
    simpa using finrank_le_of_surjective_proper hp hpr hs
  let F := Fin (Module.finrank ℂ E - 1) → ℂ
  have heq : Module.finrank ℂ E = Module.finrank ℂ (F × ℂ) := by
    simp only [Module.finrank_prod, Module.finrank_self, F, Module.finrank_fin_fun]
    omega
  let e : E ≃ₗ[ℂ] F × ℂ := LinearEquiv.ofFinrankEq _ _ heq
  exact L.isIso_pullbackUnit_of_bijective hp
    (L.bijective_pullbackOn_curve e hp (isOpenMap_of_surjective_to_curve hp hs) hs hpr hc)

end ComplexGeometry
