module

public import ComplexGeometry.Surface.Fibration.Canonical.CanonicalImageDuality
public import ComplexGeometry.Surface.Fibration.Canonical.CanonicalImageLine

/-!
# Comparing the two image lines of a genus one fibration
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
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [ConnectedSpace B] [CompactSpace B] [Nontrivial B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))

open Module LineCocycle HolomorphicModule

include hpr hc

/-- Both image lines come from the fibration. Their identification is
equivalent to the indicated two nonvanishing statements. -/
theorem exists_elliptic_image_criterion (hg : (regularFibreAtlas e hp c hd).genus = 1) :
    ∃ A R : LineCocycle ℂ B B,
      Nonempty (A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) ∧
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      (Nonempty (A.Iso (R.homLine (canonicalLine ℂ B))) ↔
        Nontrivial ((A.pullback hp).cohomology 2) ∧
        Nontrivial (((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))) := by
  obtain ⟨A,⟨α⟩⟩ := exists_canonicalImageLine_of_genus_one hp hpr e c hd hc hg
  obtain ⟨R,⟨φ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fibre_of_one_regularFibre hp hpr hd hc b).isConnected
  exact ⟨A,R,⟨α⟩,⟨φ⟩,canonicalImageIso_iff_two_twists hp φ hpr ha d α⟩

/-- For any presentation of the first image, duality for all pullbacks
detects the predicted isomorphism class of the canonical direct image. -/
theorem elliptic_canonicalImage_iff_pullbackDuality
    (hg : (regularFibreAtlas e hp c hd).genus = 1)
    {κ : Type} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    Nonempty ((R.homLine (canonicalLine ℂ B)).moduleSheaf ≅
      (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) ↔
      ∀ {ι : Type} (L : LineCocycle ℂ B ι),
        Nonempty ((L.pullback hp).Hom (canonicalLine E X) ≃ₗ[ℂ]
          Dual ℂ ((L.pullback hp).cohomology 2)) := by
  obtain ⟨A,⟨α⟩⟩ := exists_canonicalImageLine_of_genus_one hp hpr e c hd hc hg
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fibre_of_one_regularFibre hp hpr hd hc b).isConnected
  rw [← canonicalImageIso_iff_pullbackDuality hp φ hpr ha d α]
  exact ⟨fun ⟨f⟩ ↦ ⟨isoOfModuleIso (α ≪≫ f.symm)⟩,fun ⟨f⟩ ↦ ⟨f.moduleIso.symm ≪≫ α⟩⟩

end ComplexGeometry
