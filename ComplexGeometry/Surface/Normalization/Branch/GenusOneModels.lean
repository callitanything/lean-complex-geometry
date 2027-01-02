module

import ComplexGeometry.Surface.Normalization.GenusOneAlternatives
public import ComplexGeometry.Surface.Normalization.Branch.OrdinaryCusp
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Surface.Normalization.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Local models of irreducible genus-one curves -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle Module

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ Y]
  [T2Space X] [T2Space Y] [CompactSpace X] [ConnectedSpace Y]
  {S : Set X} {ν : Y → X} {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

/-- An arithmetic-genus-one curve with connected normalization is smooth, nodal, or cuspidal. -/
theorem IsCurveNormalization.genus_one_local_models (hν : IsCurveNormalization E S ν)
    (d : finrank ℂ E = 2) (hr : L.IsReducedSection s S) (hg : arithmeticGenus s = 1) :
    (IsSmoothHypersurface ℂ E S ∧ curveGenus Y = 1) ∨
    (curveGenus Y = 0 ∧ ∃! x,
      x ∈ S \ hypersurfaceRegularLocus E S ∧ hν.delta x = 1 ∧
      (∀ y, y ∈ S \ hypersurfaceRegularLocus E S → y = x) ∧
      (Nat.card ↥(ν ⁻¹' {x}) = 1 ∧ IsOrdinaryCuspAt E S x ∨
       Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E S x)) := by
  by_cases hs : IsSmoothHypersurface ℂ E S
  · left
    exact ⟨hs, ((hν.genus_one_alternatives d hr hg).resolve_right (fun h ↦ h.1 hs)).2.1⟩
  · right
    obtain ⟨hgen,x,⟨hx,hd,hu,hc⟩,_⟩ := hν.genus_one_singular_structure d hr hg hs
    refine ⟨hgen,x,⟨hx,hd,hu,?_⟩,?_⟩
    · rcases hc with h1 | h2
      · exact .inl ⟨h1,hν.cusp_of_one_branch_delta_one d hr.isAnalyticHypersurface x hd h1⟩
      · exact .inr h2
    · intro y hy
      exact hu y hy.1
end ComplexGeometry
