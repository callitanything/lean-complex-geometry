module

import ComplexGeometry.Surface.Normalization.Interpolation
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Prescribing differences of values on pairs of branches
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (K : LineCocycle E X κ)

namespace IsCurveNormalization

open CategoryTheory Limits

variable (hz : Subsingleton (moduleCohomology (divisorModule s K) 1))

include d h hr hz

theorem exists_section_branch_differences (w : B → ℂ) :
    ∃ t : (K.pullback h.holomorphic).sections, ∀ b c, i b = i c →
      t.val b - t.val c = w b - w c := by
  obtain ⟨t,ht⟩ := h.exists_section_mod_fiberPullback d hr K hz
    (fun _ y ↦ constants ℂ y.val (w y.val))
  refine ⟨t,fun b c he ↦ ?_⟩
  obtain ⟨a,ha⟩ := ht (i c)
  have hv (y : ↥(i ⁻¹' {i c})) : t.val y.val - w y.val = value a := by
    have he' := congrArg value (ha y)
    rw [map_sub,value_sectionGerm,value_fiberPullback] at he'
    exact he'
  have hb : t.val b - w b = value a := hv ⟨b,he⟩
  have hc : t.val c - w c = value a := hv ⟨c,rfl⟩
  linear_combination hb - hc

end IsCurveNormalization

end ComplexGeometry
