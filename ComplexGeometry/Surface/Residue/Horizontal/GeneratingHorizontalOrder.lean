module

import ComplexGeometry.Surface.Residue.Evaluation.FiberNondivision
import ComplexGeometry.Surface.Residue.Horizontal.HorizontalAxisOrder
import ComplexGeometry.Surface.Residue.Horizontal.MarkedPrincipalParts
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalPrincipalParts
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-!
# One horizontal curve for local generation and strict order
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle TauCeti.RiemannSurface

universe v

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
  {κ : Type*} {K : LineCocycle E X κ} {t : K.sections}

include e hc hpr hz hf in
theorem exists_generating_horizontal_order
    (hn : ¬ DividesSection (fiberDivisorSection hp b) t) :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧
          (∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U)))) ∧
          ∀ {ν : Type v} {N : LineCocycle E (fiberTube hp.continuous U) ν}
            (φ : (K.pullback (contMDiff_subtypeVal (U := fiberTube hp.continuous U))).Iso N),
            letI := hD.smooth.embeddedAtlas.chartedSpace
            let j := hD.smooth.embeddedAtlas.contMDiff_val
            ∃ y : D, y.val.val = x ∧
              (N.pullback j).vanishingOrder (N.pullbackSections j
                (φ.sectionsEquiv (K.pullbackSections contMDiff_subtypeVal t))) y <
                localMultiplicity (tubeProjection hp.continuous U ∘ (Subtype.val : D → _)) y := by
  obtain ⟨x,hr,hx,ho⟩ := exists_transverse_order_lt_fiber hp hc hpr e hf hn
  obtain ⟨H,V,hV,ht⟩ := exists_marked_principalParts hp hc hpr e hr hz hf hx
  refine ⟨x,hr,hx,V,hV,fun U hb hU ↦ ?_⟩
  obtain ⟨D,hD,hz',hs,_,hg⟩ := ht U hb hU
  refine ⟨D,hD,hz',hg,?_⟩
  intro ν N φ
  exact H.exists_order_lt_of_axis hp U hb hD φ hs ho

end ComplexGeometry
