module

public import ComplexGeometry.Torus.Albanese.Factorization
public import ComplexGeometry.Fibration.Bielliptic.Root.RootFibre
public import ComplexGeometry.Fibration.BaseChange.Tube.RootTubeSurjection

/-!
# Albanese factorization on a noncentral fibre of a root parameter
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
  [T2Space X] [T2Space B]
  {U : Opens B} {b : B} (hu : (U : Set B) ⊆ (chartAt ℂ b).source)
  (D : RootPresentation E (fun x : fibreTube hp.continuous U ↦ curveParameter b (p x.val)))
  {K : Submodule ℤ ℂ} [DiscreteTopology K] [IsZLattice ℝ K]
  {f : fibreTube hp.continuous U → EllipticQuotient K}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)

omit [T2Space B] in
include hu hf in
theorem RootPresentation.factorsThroughEllipticAlbanese_parameter_fibre {z : ℂ} (hz : z ≠ 0)
    (a : U) (ha : curveParameter b a.val = z ^ D.multiplicity)
    (hd : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hF : let C := regularFibreAtlas e hp a.val hd
          letI := C.chartedSpace
          IsBiellipticSurface F ↥(p ⁻¹' {a.val}))
    (hfib : Surjective (f ∘ fibreToTube hp a))
    (hs : ∀ r, D.parameter r = z → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) D.parameter r)) :
    let A := regularFibreAtlas e D.contMDiff_parameter z hs
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(D.parameter ⁻¹' {z}) ∧
      FactorsThroughEllipticAlbanese F (fun r : D.parameter ⁻¹' {z} ↦ f (D.projection r.val)) := by
  let A := regularFibreAtlas e D.contMDiff_parameter z hs
  let := A.chartedSpace
  let := A.isManifold
  have h := D.bielliptic_parameter_fibre e hp hu hz a ha hd hF hs
  refine ⟨h, ?_⟩
  apply h.factorsThroughEllipticAlbanese
  · exact hf.comp (D.isLocalDiffeomorph_projection.contMDiff.comp A.contMDiff_val)
  · exact D.surjective_on_tubeFibre hp hu hz a ha hfib

end ComplexGeometry
