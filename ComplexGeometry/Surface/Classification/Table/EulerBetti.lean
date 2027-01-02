module

import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
import ComplexGeometry.Topology.Betti.BettiDuality
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Topology.Betti.Euler
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Reduction

/-!
# Low first Betti numbers and Euler vanishing
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] in
theorem two_le_eulerChar_of_firstBettiNumber_zero (d : finrank ℂ E = 2)
    (hb : firstBettiNumber X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    2 ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change 2 ≤ eulerChar X
  rw [← topologicalEulerChar_eq_eulerChar X, surface_eulerChar d,hb]
  simp

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- On a compact connected Hausdorff class VII surface, the Euler characteristic vanishes exactly
when the second Betti number vanishes. The model and surface are in `Type` as in the finite-CW
comparison used to show that the Betti number is finite. -/
theorem IsClassVII.eulerChar_eq_zero_iff (h : IsClassVII E X) :
    topologicalEulerChar X = 0 ↔ bettiNumber X 2 = 0 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ h.1.dimension
  let : CompactSpace X := h.1.compact
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [h.eulerChar_eq_secondBetti,Int.natCast_eq_zero,ENat.toNat_eq_zero]
  simp [bettiNumber_ne_top_of_finiteCW]

omit [FiniteDimensional ℂ E] in
theorem MinimalModel.steps_add_two_le_eulerChar_of_firstBettiNumber_zero
    (M : MinimalModel E X) (hb : firstBettiNumber X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) + 2 ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  change (M.steps : ℤ) + 2 ≤ eulerChar X
  rw [← topologicalEulerChar_eq_eulerChar X, M.eulerChar_eq,
    topologicalEulerChar_eq_eulerChar M.Space, add_comm]
  exact add_le_add_left (two_le_eulerChar_of_firstBettiNumber_zero M.finrank
    (M.firstBettiNumber_eq.symm.trans hb)) _

end ComplexGeometry
