module

import ComplexGeometry.Fibration.DirectImage.Change
import ComplexGeometry.Surface.Elliptic.Canonical.DirectImageFormula
import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberCorrection
import ComplexGeometry.LineBundle.Tensor.EvaluationChange

/-!
# The elliptic formula for every presentation of the canonical image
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
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

include hc hg hm

/-- The canonical bundle formula with a prescribed presentation of the
direct image. It also prescribes the evaluation section. -/
theorem LineCocycle.elliptic_formula_of_directImage {ι : Type*} {A : LineCocycle ℂ B ι}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (hs : Surjective p) :
    ∃ ψ : ((A.pullback hp).tensor (multipleFiberLine hp hs)).Iso (canonicalLine E X),
      ψ.toHomLine.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom ∧
      (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b
        (multipleFiberCorrection hp hs b)) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A (multipleFiberCorrection hp hs) k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k =
          finrank ℂ (roundedLine A (multipleFiberCorrection hp hs) k).sections := by
  obtain ⟨_,C,γ,ξ,he,hQ,hK⟩ := exists_elliptic_canonical_formula hp e c hd hc hg hm
  obtain ⟨ψ,hψ⟩ := exists_tensorIso_of_evaluation hp γ φ he
  refine ⟨ψ,hψ,?_,?_⟩
  · intro b
    have ht := (hQ b).map_iso (ξ.toHomLine.symm.trans ψ.toHomLine)
    rw [← he,Iso.sectionsEquiv_change,hψ] at ht
    exact ht
  · intro k
    obtain ⟨⟨γk⟩,hk⟩ := hK k
    let f : A.Iso C := isoOfModuleIso (φ ≪≫ γ.symm)
    let g : (roundedLine A (multipleFiberCorrection hp hs) k).Iso
        (roundedLine C (multipleFiberCorrection hp hs) k) :=
      (f.power k).tensor (Iso.refl _)
    exact ⟨⟨g.moduleIso ≪≫ γk⟩,hk.trans g.finrank_eq.symm⟩

end ComplexGeometry
