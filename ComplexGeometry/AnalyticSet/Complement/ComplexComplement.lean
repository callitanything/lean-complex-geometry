module

public import ComplexGeometry.Topology.Period.Extension.ThinPeriod
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Complex.Basic
import ComplexGeometry.Topology.Connectedness.TraceConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Extending periods across a complex submanifold in codimension at least two
-/

@[expose] public section

open Function Set TopologicalSpace Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {X E I N F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}
  [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U : Opens X}

/-- The closed complement is given by the vanishing of the normal
coordinate in holomorphic product charts. The normal and tangential
model spaces are explicit. -/
def IsComplexSubmanifoldComplement (C : ModelWithCorners ℂ E I) (N F : Type*)
    [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : Opens X) : Prop :=
  ∀ x ∉ U, ∃ e : PartialDiffeomorph C 𝓘(ℂ, N × F) X (N × F) ∞, x ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ U ↔ (e y).1 ≠ 0

namespace IsComplexSubmanifoldComplement

variable (h : IsComplexSubmanifoldComplement C N F U)
include h

theorem toTopological : IsSubmanifoldComplement N F U := by
  intro x hx
  obtain ⟨e, he, hu⟩ := h x hx
  exact ⟨e.toOpenPartialHomeomorph, he, hu⟩

variable [FiniteDimensional ℂ N] (hd : 2 ≤ finrank ℂ N)
include hd

theorem simplyConnectedTrace : HasSimplyConnectedTrace (U : Set X) := by
  have := FiniteDimensional.trans ℝ ℂ N
  apply h.toTopological.simplyConnectedTrace
  rw [← finrank_mul_finrank ℝ ℂ N, Complex.finrank_real_complex]
  omega

theorem pathConnected [ConnectedSpace X] [LocallyPathConnectedSpace U] : PathConnectedSpace U :=
  ((h.simplyConnectedTrace hd).connected U.isOpen).pathConnected

theorem extendsPeriods [PathConnectedSpace X] [LocallyPathConnectedSpace U] :
    ExtendsPeriods (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) :=
  (h.simplyConnectedTrace hd).extendsPeriods U.isOpen

end IsComplexSubmanifoldComplement

end ComplexGeometry
