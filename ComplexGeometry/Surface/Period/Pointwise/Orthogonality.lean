module

public import ComplexGeometry.Surface.Period.Pointwise.Cutoff
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import ComplexGeometry.Surface.Period.Pointwise.Integral
import ComplexGeometry.Surface.Period.Pointwise.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Orthogonality in the equality case
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis.Pointwise
open ComplexGeometry.SurfaceAnalysis.Potentials TopologicalSpace Filter Set
open scoped Topology

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓘(ℝ,E)
local notation "Two" => SmoothForm J M ℝ 2
set_option maxHeartbeats 940000
set_option backward.isDefEq.respectTransparency false
variable (h : finrank ℂ E = 2)

local notation "One" => SmoothForm J M ℝ 1
local notation "Z" => closedForms J M 2
local notation "D" => mextDerivₗ J (F:=ℝ) 1

theorem integrated_orthogonal {β γ : Two} (hβ : β ∈ Z) (hγ : γ ∈ Z)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hc : ∀ x : M, x ∈ U ∨ x ∈ V) (hα : HasPrimitive β U) (hδ : HasPrimitive γ V) :
    integrated M h β γ = 0 := by
  have hsub : Vᶜ ⊆ U := fun x hx ↦ (hc x).resolve_right hx
  obtain ⟨W,hW,hVW,hWU⟩ := normal_exists_closure_subset hV.isClosed_compl hU hsub
  obtain ⟨η,hη⟩ := hα.cutoff hU isClosed_closure hWU
  have hWV : Wᶜ ⊆ V := fun x hx ↦ by
    by_contra hn
    exact hx (hVW hn)
  obtain ⟨θ,hθ⟩ := hδ.cutoff hV hW.isClosed_compl hWV
  apply supported_pair h hβ hγ η θ
  intro x
  by_cases hx : x ∈ W
  · exact Or.inl (hη x (subset_closure hx))
  · exact Or.inr (hθ x hx)

end ComplexGeometry.SurfaceAnalysis.Pointwise
