module

import ComplexGeometry.Surface.Fibration.Canonical.CanonicalImageCriterion
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Surface.Elliptic.Residue.ResidueIso
import ComplexGeometry.Surface.Fibration.Canonical.CanonicalImageLine
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine

/-!
# Top-degree duality for pullbacks under a genus one fibration
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space B] [PreconnectedSpace X] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)

include hpr hc hg

/-- The two nonvanishing tests for the image lines follow from the
residue pairing. No minimality hypothesis is required. -/
theorem elliptic_image_nonvanishing {ι κ : Type*}
    {A : LineCocycle ℂ B ι} {R : LineCocycle ℂ B κ}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    Nontrivial ((A.pullback hp).cohomology 2) ∧
      Nontrivial (((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X)) := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  exact (canonicalImageIso_iff_two_twists hp ρ hpr ha d φ).mp
    (elliptic_residue_iso hp hpr e c hd hc hg φ ρ)

/-- Top-degree duality for every line pulled back from the base. The
comparison uses the residue isomorphism, Leray and curve duality. -/
theorem LineCocycle.elliptic_pullback_duality {ι : Type*} (L : LineCocycle ℂ B ι) :
    Nonempty ((L.pullback hp).Hom (canonicalLine E X) ≃ₗ[ℂ]
      Dual ℂ ((L.pullback hp).cohomology 2)) := by
  obtain ⟨A,⟨φ⟩⟩ := exists_canonicalImageLine_of_genus_one hp hpr e c hd hc hg
  obtain ⟨R,⟨ρ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  obtain ⟨f⟩ := elliptic_residue_iso hp hpr e c hd hc hg φ ρ
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  exact ⟨L.pullbackDualityOfIso hp ρ hpr ha d φ f⟩

end ComplexGeometry
