module

import ComplexGeometry.Surface.Fibration.DirectImage.SurfaceLineVanishing
import ComplexGeometry.Surface.Residue.Evaluation.FiberPrincipalParts
import ComplexGeometry.Fibration.Residue.Pairing.FirstImageResidueOrder
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Boundary
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Trace
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism

/-!
# The residue comparison from numerical order and fiberwise vanishing
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite TauCeti.RiemannSurface

namespace LineCocycle

variable {E : Type} {ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

namespace IsDefiningSection

variable [T2Space M]
  (hc : ∀ b, Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  (hv : ∀ b, Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) L) 1))

include hpr hc hv

omit [T2Space D] in
theorem epi_principalPartsBoundary_of_fiber_vanishing :
    Epi (principalPartsBoundary hj hs he hd hp) := by
  apply epi_of_surjective_moduleStalkMap
  intro b
  exact (eventually_surjective_principalPartsBoundary hj hs he hd hp hpr b
    (hc b) (hv b)).self_of_nhds

variable {κ : Type*} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ in
/-- With a fixed horizontal divisor and two-form, the order test and
vanishing on the individual fibers suffice on an arbitrary open base. -/
theorem existsUnique_firstImageResidue_of_fibers
    (ht : ∀ b, ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η := by
  have d : Module.finrank ℂ E = 2 := by rw [e.finrank_eq, Module.finrank_prod]; simp
  exact existsUnique_firstImageResidue_of_order hj hs e he hd hp hpr hf η φ
    ((isZero_lineImage_surface_iff hp L hc hpr d 1 (by decide)).mpr hv) ht

end IsDefiningSection

end LineCocycle

end ComplexGeometry
