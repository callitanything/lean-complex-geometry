module

public import ComplexGeometry.Sheaf.DirectImage.Curve.CurveDirectImage
public import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.AnalyticSet.Regular.RegularDensity
public import ComplexGeometry.Manifold.Chart.ChartCovers
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# The structure sheaf on the base of a proper map with connected regular fibres
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [Nontrivial B] [SigmaCompactSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hpr hs hc

omit [T2Space X] in
/-- The structure sheaf is the direct image even at singular values. -/
theorem nonempty_curveDirectImageIso :
    Nonempty (SheafOfModules.unit (holomorphicStructureSheaf ℂ B) ≅ holomorphicDirectImage hp) := by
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
  exact ⟨curveDirectImageIso e hp (isOpenMap_of_surjective_to_curve hp hs) hs hpr hc⟩

omit [T2Space X] in
theorem subsingleton_cohomology_curveDirectImage {q : ℕ}
    (h : Subsingleton (holomorphicCohomology ℂ B q)) :
    Subsingleton (moduleCohomology (holomorphicDirectImage hp) q) := by
  let := h
  obtain ⟨e⟩ := nonempty_curveDirectImageIso hp hpr hs hc
  exact (moduleCohomologyEquiv q e).surjective.subsingleton

end ComplexGeometry
