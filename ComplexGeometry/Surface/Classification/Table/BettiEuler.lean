module

import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Topology.Betti.Euler
import ComplexGeometry.Topology.Betti.BettiDuality
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Morse.CWModel

/-! # Euler and second Betti numbers for torsion rows -/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] in
/-- On a compact connected Hausdorff complex surface with first Betti number zero, the Euler
characteristic is `k + 2` exactly when the second Betti number is `k`. The model and manifold lie
in `Type`, matching the current surface Betti comparison. -/
theorem eulerChar_eq_add_two_iff (d : finrank ℂ E = 2) (hb : firstBettiNumber X = 0)
    (k : ℕ) :
    topologicalEulerChar X = k + 2 ↔ bettiNumber X 2 = (k : ℕ∞) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [d]; decide)
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [surface_eulerChar d, hb, ENat.toNat_zero]
  constructor
  · intro he
    have h : (bettiNumber X 2).toNat = k := by omega
    exact (ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW X 2)).symm.trans
      (congrArg Nat.cast h)
  · intro he
    rw [he, ENat.toNat_natCast]
    omega

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- For a K3 surface, Euler characteristic 24 is equivalent to second Betti number 22. -/
theorem IsK3Surface.eulerChar_eq_twentyFour_iff (h : IsK3Surface E X) :
    topologicalEulerChar X = 24 ↔ bettiNumber X 2 = 22 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [h.1.dimension]; decide)
  let : CompactSpace X := h.1.compact
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  simpa using eulerChar_eq_add_two_iff h.1.dimension h.firstBettiNumber_eq_zero 22

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- For an Enriques surface, Euler characteristic 12 is equivalent to second Betti number 10. -/
theorem IsEnriquesSurface.eulerChar_eq_twelve_iff (h : IsEnriquesSurface E X) :
    topologicalEulerChar X = 12 ↔ bettiNumber X 2 = 10 := by
  let : CompactSpace X := h.1.compact
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  simpa using eulerChar_eq_add_two_iff h.1.dimension h.2.1 10


end ComplexGeometry
