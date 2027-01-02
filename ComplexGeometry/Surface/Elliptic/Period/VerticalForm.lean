module

import ComplexGeometry.Surface.Elliptic.Canonical.EvaluationCorrection
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.Surface.Elliptic.DirectImage.ImageDuality
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageDegree
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveCorrection
import ComplexGeometry.Fibration.Connected.SingleRegularFiber

/-!
# A normalized relative form on a relatively minimal elliptic surface
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

open CategoryTheory Module

include hc hg hm in

/-- The line of time parameters has degree minus the holomorphic Euler
characteristic. Evaluation has the precise primitive power in every
fiber, for one fixed isomorphism on the entire base. -/
theorem exists_elliptic_vertical_form :
    ∃ (R : LineCocycle ℂ B B)
      (φ : (R.homLine (canonicalLine ℂ B)).moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf),
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      structureEulerChar E X = -R.degree ∧
      IsPrimitiveCorrection hp hs (evaluationHom hp φ.hom) := by
  have hpr := hp.continuous.isProperMap
  obtain ⟨R,⟨ρ⟩,⟨φ⟩⟩ := exists_elliptic_image_duality hp hpr e c hd hc hg
  have ha : ∀ b, IsConnected (p ⁻¹' {b}) :=
    fun b ↦ (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  have d : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
  exact ⟨R,φ,⟨ρ⟩,structureEulerChar_eq_neg_degree_firstImage hp hpr ha d ρ,
    isPrimitiveCorrection_evaluationHom hp hs e c hd hc hg hm φ⟩


theorem IsEllipticFibration.exists_vertical_form (f : IsEllipticFibration E p)
    (hm : IsRelativelyMinimal E p) :
    ∃ (R : LineCocycle ℂ B B)
      (U : ((R.homLine (canonicalLine ℂ B)).pullback f.holomorphic).Hom (canonicalLine E X)),
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage f.holomorphic) ∧
      structureEulerChar E X = -R.degree ∧
      IsPrimitiveCorrection f.holomorphic f.surjective U := by
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  obtain ⟨R,φ,hR,hχ,hU⟩ :=
    exists_elliptic_vertical_form f.holomorphic f.surjective e c hd hc hg hm
  exact ⟨R,evaluationHom f.holomorphic φ.hom,hR,hχ,hU⟩

end ComplexGeometry
