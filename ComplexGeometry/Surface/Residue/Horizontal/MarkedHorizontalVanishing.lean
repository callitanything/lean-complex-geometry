module

import ComplexGeometry.Surface.Residue.Horizontal.HorizontalVanishingBound
import ComplexGeometry.Fibration.Tube.Filling.FiberDensityOnTube
import ComplexGeometry.Surface.Residue.Horizontal.HorizontalComponents
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalCurve
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTubeDisc
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# A horizontal curve through a marked point with vanishing on the Cartier fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

universe u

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

include hc hpr e hr hz hf hx in
theorem exists_marked_horizontal_vanishing :
    ∃ (H : HorizontalBox E p b x) (V : Opens B), b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ D : Set (fiberTube hp.continuous U),
          IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D ∧
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ H.discOn hp.continuous U (H.chart x).1 ⊆ D ∧
          ∀ {ι : Type u} {L : LineCocycle E (fiberTube hp.continuous U) ι} {s : L.sections},
            IsDefiningSection s D → Subsingleton (moduleCohomology
              (divisorModule (fiberDivisorSection (contMDiff_tubeProjection hp U) ⟨b,hb⟩) L) 1) := by
  have d : Module.finrank ℂ E = 2 := by rw [e.finrank_eq,Module.finrank_prod]; simp
  have hk : IsCompact (p ⁻¹' {b}) := hpr.isCompact_preimage isCompact_singleton
  have ha : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
    rw [← fiberDivisor_support hp b]
    exact (show IsCompactDivisor (fiberDivisorSection hp b) from
      ⟨hc,by rw [fiberDivisor_support]; exact hk⟩).hypersurface
  obtain ⟨H,V,hV,ht⟩ := exists_marked_horizontal_curves ha hk hr hz hf hx hp e
  refine ⟨H,V,hV,fun U hb hU ↦ ?_⟩
  obtain ⟨n,_,hn⟩ := exists_point_bound_horizontal.{u} (contMDiff_tubeProjection hp U)
    (dense_fiberDivisor_onTube hp hc hb) (isProperMap_tubeProjection hp.continuous hpr U) d
  obtain ⟨D,hD,hs,ht',hm⟩ := ht U hb hU n
  exact ⟨D,hD,hs,ht',hn hD hm⟩

end ComplexGeometry
