module

import ComplexGeometry.Topology.Duality.FourManifold.FourEuler
import ComplexGeometry.Surface.Fibration.Divisor.FiberEulerNumber
public import ComplexGeometry.Topology.Betti.Euler
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Manifold.Topology.ComplexDuality

/-!
# Second Betti numbers of connected smooth surface fibers
-/

public section

open Function Module TauCeti
open scoped Manifold ContDiff ENat

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [CompactSpace M]

omit [FiniteDimensional ℂ E] in
/-- The Euler characteristic of a compact connected Hausdorff complex surface is the alternating
sum of its Betti numbers. The model and surface are in `Type` as in the four-manifold comparison. -/
theorem surface_eulerChar [ConnectedSpace M] (hd : finrank ℂ E = 2) :
    topologicalEulerChar M = 2 - 2 * ((firstBettiNumber M).toNat : ℤ) +
      ((bettiNumber M 2).toNat : ℤ) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hd
  let := ComplexManifold.finiteCWType M 𝓘(ℂ,E) (n := ∞) (by simp)
  rw [topologicalEulerChar_eq_eulerChar]
  exact eulerChar_eq_bettiNumbers_four (complexFundamentalOrientation M (r := 1) hd)
    (real_dimension_of_complex (r := 1) hd)

variable {B : Type*} [TopologicalSpace B] [T1Space B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B) (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hd : finrank ℂ E = 3) (hb : bettiNumber M 2 = 0) (hc : ConnectedSpace ↥(p ⁻¹' {b}))

include hp hy hd hb hc

/-- The only extra requirement on the regular value is connectedness of its fiber. -/
theorem regularFiber_surface_bettiNumbers :
    bettiNumber ↥(p ⁻¹' {b}) 2 + 2 = 2 * firstBettiNumber ↥(p ⁻¹' {b}) ∧
    1 ≤ firstBettiNumber ↥(p ⁻¹' {b}) ∧ Even (bettiNumber ↥(p ⁻¹' {b}) 2) ∧
    (bettiNumber ↥(p ⁻¹' {b}) 2 = 0 ↔ firstBettiNumber ↥(p ⁻¹' {b}) = 1) := by
  let D := EuclideanSpace ℂ (Fin 2)
  let e := fiberModelEquiv (r := 1) hd
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage hp.continuous).isCompact
  let := regularFiber_finiteCWType hp b hy e
  have hD : finrank ℂ D = 2 := by simp [D]
  let o := complexFundamentalOrientation ↥(p ⁻¹' {b}) (r := 1) hD
  have hr := real_dimension_of_complex (r := 1) hD
  have h := regularFiber_eulerChar_eq_zero_of_bettiNumber_eq_zero hp b hy (r := 1) hd hb
  exact ⟨(eulerChar_eq_zero_iff_four o hr).mp h, bettiNumbers_of_eulerChar_eq_zero_four o hr h⟩

end ComplexGeometry
