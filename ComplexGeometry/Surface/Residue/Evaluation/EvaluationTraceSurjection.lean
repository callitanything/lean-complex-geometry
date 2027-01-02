module

import ComplexGeometry.Surface.Residue.Evaluation.EvaluationHorizontalTrace
import ComplexGeometry.LineBundle.Stalk.LineStalkSurjection
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Two surjections from principal parts on a common neighborhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

open CategoryTheory Opposite TauCeti.RiemannSurface

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

include hc hz hf in
/-- For every choice of local frame, both maps from the same sheaf
of principal parts are surjective on all sufficiently close stalks. -/
theorem exists_evaluation_trace_surjections :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧ V ≤ A.domain (A.indexAt b) ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          ∀ s : A.sectionsOn U, (∀ y, s.val y ≠ 0) →
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fiberTube hp.continuous U
          let ηU := canonicalOpenEquiv E T (directApp hp φ.hom U s)
          ∀ᶠ y in 𝓝 (⟨b,hb⟩ : U), Surjective (moduleStalkMap y (hD.boundary f)) ∧
            Surjective (moduleStalkMap y (hD.trace f e g ηU)) := by
  obtain ⟨x,hr,hx,V,hV,ha,ht⟩ := exists_evaluation_horizontal_trace hp hc hpr e hz hf φ
  refine ⟨x,hr,hx,V,hV,ha,fun U hb hU ↦ ?_⟩
  obtain ⟨D,hD,hs,hx',hg,h⟩ := ht U hb hU
  refine ⟨D,hD,hs,hx',fun s hs' ↦ hg.and ?_⟩
  let f := contMDiff_tubeProjection hp U
  let g := isProperMap_tubeProjection hp.continuous hpr U
  let ηU := canonicalOpenEquiv E (fiberTube hp.continuous U) (directApp hp φ.hom U s)
  let τ := hD.trace f e g ηU
  exact (isOpen_surjective_stalkMap τ).eventually_mem
    ((surjective_stalkMap_iff_exists_ne_zero_app τ _).mpr (h s hs'))

end ComplexGeometry
