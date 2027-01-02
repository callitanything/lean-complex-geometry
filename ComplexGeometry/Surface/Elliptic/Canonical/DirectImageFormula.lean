module

import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberProduct
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberCorrection
import ComplexGeometry.LineBundle.Tensor.TensorFromHom
import ComplexGeometry.Surface.Fibration.Divisor.RegularGenus
import ComplexGeometry.Surface.Elliptic.Canonical.Plurigenera
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Surface.Elliptic.Fibers
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# The canonical line of a relatively minimal elliptic surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))


open CategoryTheory CurveDivisor

include hc in
/-- The canonical bundle of a relatively minimal elliptic surface, expressed
in terms of its direct image. A single connected regular fiber of genus
one suffices. The isomorphism realizes evaluation by the product of the
primitive sections with their geometric coefficients. -/
theorem LineCocycle.exists_elliptic_canonical_formula
    (hg : (regularFiberAtlas e hp c hd).genus = 1) (hm : IsRelativelyMinimal E p) :
    ∃ (hs : Surjective p) (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (ψ : ((A.pullback hp).tensor (multipleFiberLine hp hs)).Iso (canonicalLine E X)),
      ψ.toHomLine.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom ∧
      (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b
        (multipleFiberCorrection hp hs b)) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A (multipleFiberCorrection hp hs) k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k =
          finrank ℂ (roundedLine A (multipleFiberCorrection hp hs) k).sections := by
  have hs := surjective_of_nonempty_regularFiber hp hp.continuous.isProperMap hd hc.nonempty
  let S := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}
  have hS : S.Finite := finite_criticalValues_curve hp hp.continuous.isClosedMap
  have hr : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
    fun b hb x hx ↦ Classical.byContradiction fun hn ↦ hb ⟨x,hn,hx⟩
  obtain ⟨A,φ,Q,hQ,_,_,hfac,himage⟩ := exists_elliptic_formula hp e hS hr
    (fun b _ ↦ (isPathConnected_fiber_of_one_regularFiber hp hp.continuous.isProperMap hd hc b).isConnected)
    (fun b hb ↦ (genus_regularFiber_eq hp b e c hd hc (hr b hb)).trans hg) hm
  have hq : Q = multipleFiberCorrection hp hs := by
    ext b
    let D := IsCompactDivisor.of_surjective_fiber hp b hs
    let := D.finite.fintype
    exact (hfac b D).1
  subst Q
  suffices ∃ f : (multipleFiberLine hp hs).Iso
      ((A.pullback hp).homLine (canonicalLine E X)),
      f.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom by
    obtain ⟨f,hf⟩ := this
    exact ⟨hs,A,φ,f.ofHomLine,(f.toHomLine_ofHomLine_sections _).trans hf,hQ,himage⟩
  apply exists_multipleFiberIso hp hs
  intro b
  let D := IsCompactDivisor.of_surjective_fiber hp b hs
  let := D.finite.fintype
  obtain ⟨f,he,hf⟩ := (hfac b D).2
  exact ⟨f,he,fun x hx hz ↦ (hf x hz).2 hx⟩

end ComplexGeometry
