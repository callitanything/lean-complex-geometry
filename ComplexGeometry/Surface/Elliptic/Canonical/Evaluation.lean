module

public import ComplexGeometry.Surface.Elliptic.Fibers
import ComplexGeometry.Surface.Elliptic.Canonical.GeometricRatio
import ComplexGeometry.Fibration.Canonical.CanonicalFiberFormula
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Fibration.Divisor.VerticalCanonicalFactor

/-!
# Direct images for elliptic surfaces and coefficients on the primitive fibers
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
theorem LineCocycle.exists_elliptic_directImage_formula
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
        ∃ n : ℕ, n < D.multiplicity ∧ Q b = (n : ℚ) / D.multiplicity ∧
          ∃ f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X)),
            f.mapSections (D.primitiveLine.powSection D.primitiveSection n) =
              evaluationHom hp φ.hom ∧
            ∀ x, f.val x = 0 → p x ∈ S \ {b}) ∧
      ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
        plurigenus E X k = finrank ℂ (roundedLine A Q k).sections := by
  obtain ⟨-,hs,hconn⟩ := isOpenMap_and_connected_fibers_off_finite hp hS hc
  have d : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
  obtain ⟨A,φ,Q,hQ,hbound,-,hne,hzero,himage⟩ := exists_canonical_directImage_formula e hp
    hp.continuous.isProperMap hS hd hc (order_one_of_genus_one hp e hd hc hg)
  refine ⟨A,φ,Q,?_,hne,hzero,?_,himage⟩
  · intro b
    have D := IsCompactDivisor.of_surjective_fiber hp b hs
    let := D.finite.fintype
    exact (D.exists_geometric_coefficient hp b A d hs hm hS hne (hconn b)
      (hQ b) (hbound b).2).1
  · intro b D _
    exact (D.exists_geometric_coefficient hp b A d hs hm hS hne (hconn b)
      (hQ b) (hbound b).2).2

end ComplexGeometry
