module

import ComplexGeometry.Surface.Residue.Horizontal.GeneratingHorizontalOrder
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
import ComplexGeometry.LineBundle.Canonical.CanonicalOpenJacobian
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup

/-!
# A local generator detected by a nonzero residue
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

open Opposite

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
  (η : (canonicalLine E X).sections)

include hc hz hf in
/-- If the canonical section cannot be divided by the whole Cartier
fiber, one curve supplies both generation and a nonzero trace value. -/
theorem exists_generating_horizontal_trace
    (hn : ¬ DividesSection (fiberDivisorSection hp b) η) :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          (∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U)))) ∧
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fiberTube hp.continuous U
          let ηU := canonicalOpenEquiv E T ((canonicalLine E X).toOpen T η)
          ∃ (W : Opens U) (hw : (⟨b,hb⟩ : U) ∈ W) (v : (hD.parts f).val.obj (op W)),
            (show (canonicalLine ℂ U).sectionsOn W from
              (hD.trace f e g ηU).val.app (op W) v).val ⟨⟨b,hb⟩,hw⟩ ≠ 0 := by
  obtain ⟨x,hr,hx,V,hV,ht⟩ := exists_generating_horizontal_order.{0} hp hc hpr e hz hf hn
  refine ⟨x,hr,hx,V,hV,fun U hb hU ↦ ?_⟩
  obtain ⟨D,hD,hs,hg,ho⟩ := ht U hb hU
  let T := fiberTube hp.continuous U
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  obtain ⟨y,hy,hh⟩ := ho (jacobianIso (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) T))
  refine ⟨D,hD,hs,⟨y.val,y.property,hy⟩,hg,?_⟩
  apply (hD.exists_trace_ne_zero_iff (contMDiff_tubeProjection hp U) e
    (isProperMap_tubeProjection hp.continuous hpr U) _ ⟨b,hb⟩).mpr
  refine ⟨y,Subtype.ext (show p y.val.val = b by rw [hy]; exact hr.1),?_⟩
  rw [← jacobianIso_subtypeVal_sectionsEquiv]
  exact hh

end ComplexGeometry
