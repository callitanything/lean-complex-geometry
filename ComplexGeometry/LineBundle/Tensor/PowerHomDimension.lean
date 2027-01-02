module

import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Morphism.Basic

/-! # Dimensions of section spaces for Hom bundles between powers of a line bundle -/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem finrank_homLine_power_self {ι : Type*} (A : LineCocycle E M ι) (m : ℤ) :
    finrank ℂ ((A.power m).homLine A).sections = finrank ℂ (A.power (1 - m)).sections := by
  have he := (A.powerAddIso (-m) 1).finrank_eq
  rw [A.power_one, ← sub_eq_neg_add] at he
  rwa [homLine, power_power, mul_neg_one]


end ComplexGeometry.LineCocycle
