module

public import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageDegree
public import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine
public import ComplexGeometry.Sheaf.DirectImage.Curve.CurveBaseEdge
public import ComplexGeometry.Surface.Fibration.DirectImage.HolomorphicSecondVanishing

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
/-- One connected regular fibre of genus one suffices to express
the cohomology dimensions in terms of the first image line, and to
compute the degree of its dual tensored with the base canonical line. -/
theorem exists_elliptic_firstImage_invariants (hg : (regularFibreAtlas e hp c hd).genus = 1) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      finrank ℂ (holomorphicCohomology E X 1) = curveGenus B + finrank ℂ R.sections ∧
      finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (R.cohomology 1) ∧
      structureEulerChar E X = -R.degree ∧
      (R.homLine (canonicalLine ℂ B)).degree =
        2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X := by
  obtain ⟨R,⟨φ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fibre_of_one_regularFibre hp hpr hd hc b).isConnected
  have hs : Surjective p := fun b ↦ (ha b).nonempty
  exact ⟨R,⟨φ⟩,
    finrank_holomorphicCohomology_one_of_line hp hpr hs (fun b _ ↦ (ha b).isPreconnected) φ,
    ((holomorphicSecondDirectImageEquiv hp hpr ha d).trans
      (moduleCohomologyEquiv 1 φ.symm)).finrank_eq,
    structureEulerChar_eq_neg_degree_firstImage hp hpr ha d φ,
    degree_firstImage_hom_canonicalLine hp hpr ha d φ⟩

end ComplexGeometry
