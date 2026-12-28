module

public import ComplexGeometry.LineBundle.Root.Component.TrivialDegrees
public import ComplexGeometry.Fibration.Bielliptic.Fibre.FibrePower
public import ComplexGeometry.Fibration.Connected.ProperFibrePaths

/-!
# The twelfth canonical power near an irreducible fibre with bi-elliptic neighbours
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] [T2Space B] [PreconnectedSpace X] [Nontrivial B]
  (hpr : IsProperMap p) (hsurj : Surjective p)
  (hF : ∀ a : B, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    let A := regularFibreAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))

include hF hpr hsurj in
theorem exists_open_twelve_mem_trivialDegrees_of_bielliptic (b : B)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) :
    ∃ O : Opens B, b ∈ O ∧
      ∀ (U : Opens B), b ∈ U → U ≤ O → IsConnected (U : Set B) →
        (U : Set B) ⊆ (chartAt ℂ b).source →
        (∀ z, p z ∈ U → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) →
        ∀ D : RootPresentation E (fun x : fibreTube hp.continuous U ↦ curveParameter b (p x.val)),
          D.IsReduced → 12 ∈ trivialDegrees E D.Cover := by
  have hc : ∀ a, IsConnected (p ⁻¹' {a}) := by
    intro a
    apply isConnected_fibre_proper hp hpr hsurj
    intro c hd
    exact (bielliptic_regularFibre e hp c hd (hF c hd)).1.isPreconnected
  exact exists_open_trivialDegrees_of_root e hp hpr hc
    (fun a hd ↦ (bielliptic_regularFibre e hp a hd (hF a hd)).2.2) b hi

end ComplexGeometry
