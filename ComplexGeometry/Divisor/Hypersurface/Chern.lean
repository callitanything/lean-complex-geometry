module

import ComplexGeometry.Divisor.Hypersurface.Adjunction
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Divisor.Hypersurface.Cartier
public import ComplexGeometry.Divisor.NormalBundle.NormalLine
import ComplexGeometry.LineBundle.Chern.Operations

/-!
# The canonical class of a smooth hypersurface

Both the canonical class and the normal class of a closed smooth
hypersurface are restrictions from the ambient manifold.
-/

public section

open Function Set Module ANNS.AlgebraicTopology
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {F E : Type*} {X M : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X] [T2Space X] [ParacompactSpace X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [ParacompactSpace M]
  {i : X → M} (h : IsSmoothHypersurface F E (range i))
  (e : E ≃ₗ[ℂ] F × ℂ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

namespace IsSmoothHypersurface

include hinj

theorem normal_firstChern :
    (normalLine hi).firstChern =
      singularPullback ℤ (⟨i,hi.continuous⟩ : C(X,M)) 2 (h.line).firstChern :=
  (h.normalIso hi hinj).firstChern_eq.trans ((h.line).firstChern_pullback hi)

theorem canonical_firstChern :
    (canonicalLine F X).firstChern = singularPullback ℤ (⟨i,hi.continuous⟩ : C(X,M)) 2
      ((canonicalLine E M).firstChern + (h.line).firstChern) := by
  rw [← (h.adjunction hi hinj).firstChern_eq,LineCocycle.firstChern_pullback,
    LineCocycle.firstChern_tensor]

end IsSmoothHypersurface

include hi hinj e

theorem normal_rationalFirstChern_of_bettiNumber_eq_zero (hemb : Topology.IsClosedEmbedding i)
    (hb : bettiNumber M 2 = 0) : (normalLine hi).rationalFirstChern = 0 := by
  have h := isSmoothHypersurface_of_closedEmbedding e hi hemb hinj
  exact (h.normalIso hi hinj).rationalFirstChern_eq.trans
    ((h.line).rationalFirstChern_pullback_eq_zero hi
      ((h.line).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb))

theorem hypersurface_rationalFirstChern_of_bettiNumber_eq_zero
    (hemb : Topology.IsClosedEmbedding i) (hb : bettiNumber M 2 = 0) :
    (canonicalLine F X).rationalFirstChern = 0 := by
  have h := isSmoothHypersurface_of_closedEmbedding e hi hemb hinj
  let L := (canonicalLine E M).tensor (h.line)
  exact (h.adjunction hi hinj).rationalFirstChern_eq.symm.trans
    (L.rationalFirstChern_pullback_eq_zero hi
      (L.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb))

end ComplexGeometry
