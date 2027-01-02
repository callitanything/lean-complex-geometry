module

import ComplexGeometry.Fibration.Evaluation.EvaluationNondivision
import ComplexGeometry.LineBundle.Canonical.CanonicalFrameEvaluation
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Surface.Residue.Horizontal.GeneratingHorizontalOrder

/-!
# The same generating curve works for every local direct image frame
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
theorem exists_evaluation_horizontal_trace :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧ V ≤ A.domain (A.indexAt b) ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          (∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U)))) ∧
          ∀ s : A.sectionsOn U, (∀ y, s.val y ≠ 0) →
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fiberTube hp.continuous U
          let ηU := canonicalOpenEquiv E T (directApp hp φ.hom U s)
          ∃ (W : Opens U) (hw : (⟨b,hb⟩ : U) ∈ W) (v : (hD.parts f).val.obj (op W)),
            (show (canonicalLine ℂ U).sectionsOn W from
              (hD.trace f e g ηU).val.app (op W) v).val ⟨⟨b,hb⟩,hw⟩ ≠ 0 := by
  obtain ⟨x,hr,hx,V,hV,ht⟩ := exists_generating_horizontal_order hp hc hpr e hz hf
    (not_divides_evaluationHom hp φ b)
  refine ⟨x,hr,hx,V ⊓ A.domain (A.indexAt b),⟨hV,A.mem_domain b⟩,inf_le_right,fun U hb hU ↦ ?_⟩
  obtain ⟨D,hD,hs,hg,ho⟩ := ht U hb (hU.trans inf_le_left)
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  have hxD : x ∈ Subtype.val '' D := by
    have hf₀ := A.localFrame_ne_zero (hU.trans inf_le_right)
    obtain ⟨y,hy,_⟩ := ho (canonicalFrameEvaluation hp hf₀)
    exact ⟨y.val,y.property,hy⟩
  refine ⟨D,hD,hs,hxD,hg,fun s hs' ↦ ?_⟩
  obtain ⟨y,hy,hh⟩ := ho (canonicalFrameEvaluation hp hs')
  apply (hD.exists_trace_ne_zero_iff (contMDiff_tubeProjection hp U) e
    (isProperMap_tubeProjection hp.continuous hpr U) _ ⟨b,hb⟩).mpr
  refine ⟨y,Subtype.ext (show p y.val.val = b by rw [hy]; exact hr.1),?_⟩
  rw [← canonicalFrameEvaluation_apply hp φ.hom hs']
  exact hh

end ComplexGeometry
