module

import ComplexGeometry.Topology.Period.Extension.ThinChart
public import ComplexGeometry.Topology.Period.Extension.SimpleTrace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD

/-!
# Adding back submanifolds of real codimension at least three
-/

@[expose] public section

open Function Set TopologicalSpace Module

namespace ComplexGeometry

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Opens X}

/-- The deleted set is locally the zero locus of the first coordinate
in a topological product chart. -/
def IsSubmanifoldComplement (E F : Type*) [TopologicalSpace E] [Zero E] [TopologicalSpace F]
    (U : Opens X) : Prop :=
  ∀ x ∉ U, ∃ e : OpenPartialHomeomorph X (E × F), x ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ U ↔ (e y).1 ≠ 0

namespace IsSubmanifoldComplement

variable (h : IsSubmanifoldComplement E F U) (hd : 3 ≤ finrank ℝ E)
include h hd

theorem simplyConnectedTrace : HasSimplyConnectedTrace (U : Set X) := by
  intro x hx V hv
  obtain ⟨e, he, hu⟩ := h x hx
  exact exists_simplyConnected_trace hx e he hu hd hv

theorem extendsPeriods [PathConnectedSpace X] [LocallyPathConnectedSpace U] :
    ExtendsPeriods (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) :=
  (h.simplyConnectedTrace hd).extendsPeriods U.isOpen

end IsSubmanifoldComplement

end ComplexGeometry
