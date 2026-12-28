module

public import ComplexGeometry.Fibration.Sphere.Period.IntegralImage
public import ComplexGeometry.Sheaf.Fibre.Evaluation.FibreCoefficientValue
public import ComplexGeometry.Fibration.Sphere.Edge.FirstEdge

/-!
# An integral section over the sphere detected on every full fibre
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

/-- For a surjection onto the sphere with connected regular fibres,
vanishing of the second Betti number produces a single integral section.
Its holomorphic image, regarded as a cohomology class of the total space
via the edge isomorphism, is nonzero on every fibre with all multiplicities. -/
theorem exists_integralFibreClass_sphere (hb : bettiNumber X 2 = 0) :
    ∃ (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤) (β : holomorphicCohomology E X 1),
      integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp β ∧
      ∀ b : RiemannSphere,
        let v := integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap
          b (U := ⊤) trivial γ
        v ≠ 0 ∧ holomorphicFibreRestriction hp b 1 β ≠ 0 ∧
          holomorphicFibreRestriction hp b 1 β =
            Sheaf.H.map (constantToFibre hp b (Int.castRingHom ℂ).toAddMonoidHom) 1 v := by
  let a : RiemannSphere := Classical.choice inferInstance
  obtain ⟨n, hn, β, γ, hβ, hexp, hloc, hedge, hvalues⟩ :=
    exists_integralFirstToHolomorphic_sphere hp hsurj hc hb a
  refine ⟨γ, β, hedge, ?_⟩
  intro b
  have hpne : ∃ x, p x ≠ b := by
    obtain ⟨c, hcb⟩ := exists_ne b
    obtain ⟨x, hx⟩ := hsurj c
    exact ⟨x, hx ▸ hcb⟩
  refine ⟨(hvalues b).1, holomorphicFibreRestriction_ne_zero hp b hpne 1 β ?_, ?_⟩
  · exact (hvalues b).2.2.1 ▸ (hvalues b).2.1
  · have hh := holomorphicFirstFibreValue_integralFirstToHolomorphic hp b
      hp.continuous.isProperMap γ
    rw [hedge, holomorphicFirstFibreValue_edge] at hh
    exact hh

end ComplexGeometry
