module

import ComplexGeometry.Curve.Branch.LocalModelIncompatibility
public import ComplexGeometry.Surface.Normalization.Branch.OrdinaryCusp
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # A cusp is not an ordinary node -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X} {x : X}

/-- The cusp and node local models are disjoint. -/
theorem IsOrdinaryCuspAt.not_node (h : IsOrdinaryCuspAt E S x) :
    ¬IsOrdinaryDoublePointAt E S x := by
  obtain ⟨q,hq,hq0,heq⟩ := h
  exact not_node_of_cusp_equation hq hq0 heq

end ComplexGeometry
