module

import ComplexGeometry.Surface.Elliptic.Adjunction.SmoothFiberRatio
import ComplexGeometry.Surface.Elliptic.Canonical.Evaluation
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Adjunction.SmoothFiberOrder

/-!
# The direct image formula with the coefficient at each smooth multiple fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {S : Set B} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

open CategoryTheory CurveDivisor

include hS hc in
theorem LineCocycle.exists_elliptic_formula_smooth_multiple
    (hg : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
      (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
      (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
      (∀ b ∉ S, Q b = 0) ∧
      (∀ (b : B) (D : IsCompactDivisor (fiberDivisorSection hp b))
        [Fintype ↥(divisorComponents (fiberDivisorSection hp b))],
        (1 < D.multiplicity → IsSmoothHypersurface ℂ E (p ⁻¹' {b})) →
        Q b = 1 - (D.multiplicity : ℚ)⁻¹ ∧
        ∃ f : (D.primitiveLine.power (↑(D.multiplicity-1 : ℕ))).Hom
          ((A.pullback hp).homLine (canonicalLine E X)),
          f.mapSections (D.primitiveLine.powSection D.primitiveSection (D.multiplicity-1)) =
            evaluationHom hp φ.hom ∧
          ∀ x, f.val x = 0 → p x ∈ S \ {b}) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k = finrank ℂ (roundedLine A Q k).sections := by
  obtain ⟨A,φ,Q,hQ,hne,hzero,hfac,himage⟩ :=
    exists_elliptic_directImage_formula hp e hS hd hc hg hm
  refine ⟨A,φ,Q,hQ,hne,hzero,?_,himage⟩
  intro b D _ hsm
  obtain ⟨n,hn,hq,f,he,hf⟩ := hfac b D
  have hnon : ∀ x, p x = b → f.val x ≠ 0 := fun x hx hz ↦ (hf x hz).2 hx
  have d : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
  have hall := (isOpenMap_and_connected_fibers_off_finite hp hS hc).2.2
  exact D.ratio_and_factor_of_succ hp b A hq he hf
    (D.coefficient_of_smooth hp b hall d A hnon hm hn hsm)

end ComplexGeometry
