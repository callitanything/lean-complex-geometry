module

import ComplexGeometry.Surface.MinimalModel.MinimalSurface
import ComplexGeometry.LineBundle.Chern.TorsionChern
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Minimality for finite canonical order

No hypothesis on the first or second homology is needed.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [T2Space M] [ParacompactSpace M]

theorem rationalFirstChern_eq_zero_of_canonicalOrder_pos (h : 0 < canonicalOrder E M) :
    (canonicalLine E M).rationalFirstChern = 0 :=
  ((isTorsion_canonicalLine_iff E M).mpr h).rationalFirstChern_eq_zero

theorem isMinimalSurface_of_canonicalOrder_pos (hd : finrank ℂ E = 2)
    (h : 0 < canonicalOrder E M) : IsMinimalSurface E M :=
  isMinimalSurface_of_rationalFirstChern_eq_zero hd
    (rationalFirstChern_eq_zero_of_canonicalOrder_pos h)

theorem IsExceptionalCurveOfFirstKind.canonicalOrder_eq_zero
    {i : RiemannSphere → M} (C : IsExceptionalCurveOfFirstKind E i) (hd : finrank ℂ E = 2) :
    canonicalOrder E M = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ C.rationalFirstChern_ne_zero hd
    (rationalFirstChern_eq_zero_of_canonicalOrder_pos h)

end ComplexGeometry
