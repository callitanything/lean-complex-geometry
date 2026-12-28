module

public import ComplexGeometry.Surface.Bielliptic.Presentation.VerticalTorsionLocus
public import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceDescent
public import ComplexGeometry.Surface.Bielliptic.Group.FibreTorsion
public import ComplexGeometry.Surface.Bielliptic.Albanese.Projection

/-!
# An analytic curve mapping onto the horizontal elliptic curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {π : d.Product → X} (h : d.IsPresentation E π)

include h

theorem isAnalyticHypersurface_torsion_image :
    IsAnalyticHypersurface E ((π ∘ d.project) '' {z : ℂ × ℂ | m • z.2 ∈ d.fibre}) := by
  let P := π ∘ d.project
  let S := {z : ℂ × ℂ | m • z.2 ∈ d.fibre}
  have hp : IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ P := fun x ↦
    (isLocalDiffeomorph_translationProjection d.lattice x).comp _ _ (h.localDiffeomorph _)
  have hs : Surjective P := h.surjective.comp Quotient.mk_surjective
  have he : P ⁻¹' (P '' S) = S := by
    apply Set.Subset.antisymm _ (subset_preimage_image _ _)
    rintro y ⟨x,hx,he⟩
    exact ((h.orbits _ _).mp he).fibre_torsion hx
  apply (isAnalyticHypersurface_preimage_iff hp hs).mp
  change IsAnalyticHypersurface _ (P ⁻¹' (P '' S))
  rw [he]
  exact isAnalyticHypersurface_vertical_torsion d.fibre d.positive

theorem exists_horizontal_hypersurface [DiscreteTopology (horizontalPeriods (π ∘ d.project))]
    {p : X → EllipticQuotient (horizontalPeriods (π ∘ d.project))}
    (he : ∀ x, p (π (d.project x)) = translationProjection (horizontalPeriods (π ∘ d.project)) x.1) :
    ∃ S : Set X, IsAnalyticHypersurface E S ∧ p '' S = univ := by
  refine ⟨_,h.isAnalyticHypersurface_torsion_image,eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨z,rfl⟩ := (show Surjective (translationProjection (horizontalPeriods (π ∘ d.project)))
    from Quotient.mk_surjective) y
  exact ⟨_,⟨(z,0),by simp,rfl⟩,he (z,0)⟩

end ComplexGeometry.BiellipticData.IsPresentation
