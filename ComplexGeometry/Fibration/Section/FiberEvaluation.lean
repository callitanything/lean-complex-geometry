module

import ComplexGeometry.Fibration.DirectImage.Frame.RegularEvaluation
public import ComplexGeometry.Fibration.Canonical.Restriction.RegularLineRestriction
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom

/-!
# Base change at a regular value for a direct image line

If the fiber has one independent section, every section on it lifts
over a trivializing open for the direct image. On compact connected
fibers a torsion line then has a nowhere vanishing evaluation section.
-/

public section

open CategoryTheory Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B M : Type} {E F ι κ : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)

include φ

theorem restrictToRegularFiber_directApp_ne_zero {U : Opens B} (b : U)
    (hd : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    {s : A.sectionsOn U} (hs : s.val b ≠ 0) :
    K.restrictToRegularFiber e hp b hd (directApp hp φ.hom U s) ≠ 0 := by
  apply (K.restrictToRegularFiber_ne_zero_iff e hp b hd _).mpr
  have h := mt (directApp_vanish_on_regular_fiber_iff e hp φ b hd s).mp hs
  push Not at h
  exact h

theorem surjective_restrictToRegularFiber_of_directImage {U : Opens B} (b : U)
    (hd : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hr : let C := regularFiberAtlas e hp b.val hd
          letI := C.chartedSpace
          letI := C.isManifold
          Module.finrank ℂ (K.pullback C.contMDiff_val).sections = 1)
    {s : A.sectionsOn U} (hs : s.val b ≠ 0) :
    Surjective (K.restrictToRegularFiber e hp b hd) :=
  K.surjective_restrictToRegularFiber_of_finrank_one e hp b hd hr
    (restrictToRegularFiber_directApp_ne_zero e hp φ b hd hs)

theorem evaluationHom_ne_zero_of_torsion (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsCompact (p ⁻¹' {b})) (hconn : IsPreconnected (p ⁻¹' {b}))
    (ht : let C := regularFiberAtlas e hp b hd
          letI := C.chartedSpace
          letI := C.isManifold
          (K.pullback C.contMDiff_val).IsTorsion) :
    ∀ x, p x = b → (evaluationHom hp φ.hom).val x ≠ 0 := by
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp hc
  let : PreconnectedSpace ↥(p ⁻¹' {b}) := isPreconnected_iff_preconnectedSpace.mp hconn
  let U := A.domain (A.indexAt b)
  let c : U := ⟨b, A.mem_domain b⟩
  let s := A.localFrame (le_refl U)
  have h := restrictToRegularFiber_directApp_ne_zero e hp φ c hd (s := s)
    (A.localFrame_ne_zero le_rfl _)
  intro x hx hx0
  let y := fiberToTube hp c ⟨x, hx⟩
  apply K.nowhere_zero_on_fiber_of_torsion e hp c hd ht h y (tubeProjection_fiberToTube hp c _)
  rw [directApp_apply]
  change (evaluationHom hp φ.hom).val x * _ = 0
  rw [hx0, zero_mul]

omit φ in
theorem hasFiberRatioAt_zero_of_canonical_evaluation
    (ψ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E M).moduleSheaf)
    (b : B) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsCompact (p ⁻¹' {b})) (hconn : IsPreconnected (p ⁻¹' {b}))
    (ht : 0 < (regularFiberAtlas e hp b hd).order) :
    HasFiberRatioAt hp (evaluationHom hp ψ.hom) b 0 := by
  refine .inl ⟨rfl, evaluationHom_ne_zero_of_torsion e hp ψ b hd hc hconn ?_⟩
  let C := regularFiberAtlas e hp b hd
  let := C.chartedSpace
  let := C.isManifold
  exact (regularFiberAdjunction e hp b hd).isTorsion_iff.mpr
    ((isTorsion_canonicalLine_iff F ↥(p ⁻¹' {b})).mpr ht)

end ComplexGeometry.LineCocycle
