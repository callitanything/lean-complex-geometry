module

public import ComplexGeometry.Surface.Elliptic.Canonical.ChangeOfPresentation
public import ComplexGeometry.Surface.Elliptic.DirectImage.ImageDuality
public import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageDegree

/-!
# Canonical bundle formula in terms of the first higher direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFibreAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

include hc hg hm

/-- The canonical bundle formula for every presentation of the first
higher direct image of the structure sheaf. -/
theorem LineCocycle.elliptic_formula_of_firstImage {κ : Type*} {R : LineCocycle ℂ B κ}
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) (hs : Surjective p) :
    let A := R.homLine (canonicalLine ℂ B)
    ∃ (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (ψ : ((A.pullback hp).tensor (multipleFibreLine hp hs)).Iso (canonicalLine E X)),
      ψ.toHomLine.sectionsEquiv (multipleFibreSection hp hs) = evaluationHom hp φ.hom ∧
      (∀ b, HasProportionalFibreAt hp (evaluationHom hp φ.hom) b
        (multipleFibreCorrection hp hs b)) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A (multipleFibreCorrection hp hs) k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k =
          finrank ℂ (roundedLine A (multipleFibreCorrection hp hs) k).sections := by
  obtain ⟨φ⟩ := elliptic_canonicalImage_of_firstImage hp hp.continuous.isProperMap e c hd hc hg ρ
  exact ⟨φ,elliptic_formula_of_directImage hp e c hd hc hg hm φ hs⟩

/-- Canonical line, all direct images of its nonnegative powers, and all
plurigenera in terms of the first higher direct image and the geometric
multiple fibres. The two degrees use the same presentation. -/
theorem LineCocycle.exists_elliptic_dual_formula :
    ∃ (hs : Surjective p) (R : LineCocycle ℂ B B),
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      structureEulerChar E X = -R.degree ∧
      let A := R.homLine (canonicalLine ℂ B)
      A.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      ∃ (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
        (ψ : ((A.pullback hp).tensor (multipleFibreLine hp hs)).Iso (canonicalLine E X)),
        ψ.toHomLine.sectionsEquiv (multipleFibreSection hp hs) = evaluationHom hp φ.hom ∧
        (∀ b, HasProportionalFibreAt hp (evaluationHom hp φ.hom) b
          (multipleFibreCorrection hp hs b)) ∧
        ∀ k : ℕ, Nonempty ((roundedLine A (multipleFibreCorrection hp hs) k).moduleSheaf ≅
          (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
          plurigenus E X k =
            finrank ℂ (roundedLine A (multipleFibreCorrection hp hs) k).sections := by
  have hpr := hp.continuous.isProperMap
  have hconn (b : B) := (isPathConnected_fibre_of_one_regularFibre hp hpr hd hc b).isConnected
  have hs : Surjective p := fun b ↦ (hconn b).nonempty
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  obtain ⟨R,⟨ρ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  exact ⟨hs,R,⟨ρ⟩,structureEulerChar_eq_neg_degree_firstImage hp hpr hconn d ρ,
    degree_firstImage_hom_canonicalLine hp hpr hconn d ρ,
    elliptic_formula_of_firstImage hp e c hd hc hg hm ρ hs⟩

end ComplexGeometry
