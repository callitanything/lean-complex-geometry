module

public import ComplexGeometry.Surface.Fibration.Divisor.FibreEulerNumber
public import ComplexGeometry.Fibration.SurfaceFibre.MinimalFibre

/-!
# Regular surface fibres when the total space has second Betti number zero

All invariants refer to the same subspace of the threefold. Only the
complex structure uses the chosen splitting of the model.
-/

public section

open TauCeti Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F M : Type} {B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [T1Space B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

theorem regularFibre_surface_invariants (e : E ≃ₗ[ℂ] F × ℂ) (hF : finrank ℂ F = 2)
    {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hb : bettiNumber M 2 = 0) :
    let A := regularFibreAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fibre hp.continuous b
    letI := regularFibre_finiteCWType hp b hy e
    IsMinimalSurface F ↥(p ⁻¹' {b}) ∧
      (canonicalLine F ↥(p ⁻¹' {b})).rationalFirstChern = 0 ∧
      complexEulerClass F (TangentSpace 𝓘(ℂ,F) : ↥(p ⁻¹' {b}) → Type) (r := 1) hF = 0 ∧
      eulerChar ↥(p ⁻¹' {b}) = 0 := by
  have hD : finrank ℂ E = 3 := by rw [e.finrank_eq, finrank_prod, hF, finrank_self]
  exact ⟨regularFibre_isMinimal_of_bettiNumber_eq_zero e hp b hy hF hb,
    regularFibre_rationalFirstChern_of_bettiNumber_eq_zero e hp b hy hb,
    regularFibre_tangentEuler_eq_zero_of_bettiNumber_eq_zero (r := 1) hF e hp b hy hb,
    regularFibre_eulerChar_eq_zero_of_bettiNumber_eq_zero hp b hy (r := 1) hD hb⟩

end ComplexGeometry
