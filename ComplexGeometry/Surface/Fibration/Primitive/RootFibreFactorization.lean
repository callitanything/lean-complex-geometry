module

public import ComplexGeometry.Fibration.Bielliptic.Root.RootAlbanese
public import ComplexGeometry.Fibration.Bielliptic.Root.RootRegular
public import ComplexGeometry.Fibration.BaseChange.Tube.RootTubeValue

/-!
# Albanese factorization over every attained nonzero root value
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
  (hd : ∀ x, p x ∈ U → p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hF : ∀ a : B, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    let A := regularFibreAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))
  (hs : ∀ a : U, a.val ≠ b → Surjective (f ∘ fibreToTube hp a))

omit [T2Space B] in
include hf hu hd hF hs in
theorem RootPresentation.exists_bielliptic_factorization {z : ℂ}
    (hz : z ≠ 0) (hex : z ∈ Set.range D.parameter) :
    ∃ h : ∀ r, D.parameter r = z → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) D.parameter r),
      let A := regularFibreAtlas e D.contMDiff_parameter z h
      letI := A.chartedSpace
      IsBiellipticSurface F ↥(D.parameter ⁻¹' {z}) ∧
        FactorsThroughEllipticAlbanese F (fun r : D.parameter ⁻¹' {z} ↦ f (D.projection r.val)) := by
  obtain ⟨a, ⟨ha, he⟩, _⟩ := D.exists_tube_value hp hu hz hex
  have hda : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    apply hd x
    · rw [hx]; exact a.property
    · rw [hx]; exact ha
  have hreg : ∀ r, D.parameter r = z → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) D.parameter r) := by
    intro r hr
    apply D.surjective_mfderiv_parameter_off_zero e hp hu hf hd hF hs r
    rw [hr]
    exact hz
  exact ⟨hreg, D.factorsThroughEllipticAlbanese_parameter_fibre e hp hu hf hz a he
    hda (hF a.val hda) (hs a ha) hreg⟩

end ComplexGeometry
