module

import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageDegree
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveBaseEdge
import ComplexGeometry.Surface.Fibration.DirectImage.HolomorphicSecondVanishing
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.SingleRegularFiber

/-!
# The first image and numerical invariants of a genus one fibration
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

include hpr hc in
/-- One connected regular fiber of genus one suffices to express
the cohomology dimensions in terms of the first image line, and to
compute the degree of its dual tensored with the base canonical line. -/
theorem exists_elliptic_firstImage_invariants (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      finrank ℂ (holomorphicCohomology E X 1) = curveGenus B + finrank ℂ R.sections ∧
      finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (R.cohomology 1) ∧
      structureEulerChar E X = -R.degree ∧
      (R.homLine (canonicalLine ℂ B)).degree =
        2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X := by
  obtain ⟨R,⟨φ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  have hs : Surjective p := fun b ↦ (ha b).nonempty
  exact ⟨R,⟨φ⟩,
    finrank_holomorphicCohomology_one_of_line hp hpr hs (fun b _ ↦ (ha b).isPreconnected) φ,
    ((holomorphicSecondDirectImageEquiv hp hpr ha d).trans
      (moduleCohomologyEquiv 1 φ.symm)).finrank_eq,
    structureEulerChar_eq_neg_degree_firstImage hp hpr ha d φ,
    degree_firstImage_hom_canonicalLine hp hpr ha d φ⟩

end ComplexGeometry
