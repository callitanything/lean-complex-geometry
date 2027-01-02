module

import ComplexGeometry.Surface.Elliptic.Residue.ResidueIso
import ComplexGeometry.Surface.Fibration.Canonical.CanonicalImageLine
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup

/-!
# Duality of the direct images in genus one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Grauert.Locality Oka.Stein.Open
open LineCocycle HolomorphicOpen

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {κ : Type*} {R : LineCocycle ℂ B κ}
  [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)

include hpr hc hg

/-- Any line representing the first image computes the canonical
direct image, even when the base is noncompact. -/
theorem elliptic_canonicalImage_of_firstImage
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    Nonempty ((R.homLine (canonicalLine ℂ B)).moduleSheaf ≅
      (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) := by
  obtain ⟨A,⟨φ⟩⟩ := exists_canonicalImageLine_of_genus_one hp hpr e c hd hc hg
  obtain ⟨f⟩ := elliptic_residue_iso hp hpr e c hd hc hg φ ρ
  exact ⟨f.moduleIso.symm ≪≫ φ⟩

/-- The first higher direct image of the structure sheaf and the direct
image of the canonical line are represented by a line and its dual
with values in the canonical line of the base. -/
theorem exists_elliptic_image_duality :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      Nonempty ((R.homLine (canonicalLine ℂ B)).moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) := by
  obtain ⟨R,⟨ρ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  exact ⟨R,⟨ρ⟩,elliptic_canonicalImage_of_firstImage hp hpr e c hd hc hg ρ⟩

end ComplexGeometry
