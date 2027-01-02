module

import ComplexGeometry.Surface.Residue.Horizontal.MarkedHorizontalVanishing
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalPrincipalParts
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTubeDisc
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Fibration.Tube.Filling.FiberDensityOnTube
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper

/-!
# Principal parts generating the first direct image near a prescribed fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hr : x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}))
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite) (hx : x ∉ Z)

include e hc hpr hr hz hf hx in
/-- A transverse horizontal curve through the mark, away from a closed
set meeting the fiber finitely, with local generation at every nearby stalk.
The vanishing concerns the full Cartier fiber, with all multiplicities. -/
theorem exists_marked_principalParts :
    ∃ (H : HorizontalBox E p b x) (V : Opens B), b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ H.discOn hp.continuous U (H.chart x).1 ⊆ D ∧
          Subsingleton (moduleCohomology (divisorModule
            (fiberDivisorSection (contMDiff_tubeProjection hp U) ⟨b,hb⟩) (hD.smooth.line)) 1) ∧
          ∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U))) := by
  obtain ⟨H,V,hV,h⟩ := exists_marked_horizontal_vanishing.{0} hp hc hpr e hr hz hf hx
  refine ⟨H,V,hV,fun U hb hU ↦ ?_⟩
  obtain ⟨D,hD,hs,ht,hv⟩ := h U hb hU
  have h₀ := hv (hD.smooth.isDefiningSection)
  exact ⟨D,hD,hs,ht,h₀,hD.eventually_surjective_boundary (contMDiff_tubeProjection hp U)
    (isProperMap_tubeProjection hp.continuous hpr U) (dense_fiberDivisor_onTube hp hc hb) h₀⟩

end ComplexGeometry
