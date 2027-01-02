module

public import ComplexGeometryHRR.NoetherFormula
public import ComplexGeometryHRR.TorsionSurfaceNumbers
public import ComplexGeometry.Surface.Classification.Table.BettiEuler
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Topology.Betti.Euler

public section

/-! Euler and second Betti numbers in the two torsion rows with vanishing first Betti number. -/

noncomputable section
namespace ComplexGeometry
open Module LineCocycle IsManifold TauCeti
open scoped ENat ContDiff Manifold TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] in
/-- On a compact connected Hausdorff complex surface with first Betti number zero and a canonical
line of positive finite order, the Euler characteristic is 24 when the order is one and 12 otherwise. -/
theorem eulerChar_of_torsion_of_firstBetti_zero
    (d : finrank ℂ E = 2) (ho : 0 < canonicalOrder E X) (hb : firstBettiNumber X = 0) :
    topologicalEulerChar X = if canonicalOrder E X = 1 then 24 else 12 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [d]; decide)
  obtain ⟨hk, hc⟩ := surface_numbers_of_torsion_of_firstBetti_zero d ho hb
  have h := noether_formula X d
  rw [hk, zero_add, hc] at h
  rw [h]
  split <;> norm_num

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- A K3 surface has topological Euler characteristic 24. -/
theorem IsK3Surface.eulerChar_eq_twentyFour (h : IsK3Surface E X) :
    topologicalEulerChar X = 24 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [h.1.dimension]; decide)
  let : CompactSpace X := h.1.compact
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  simpa [h.2.1] using eulerChar_of_torsion_of_firstBetti_zero h.1.dimension
    (by rw [h.2.1]; decide) h.firstBettiNumber_eq_zero

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- An Enriques surface has topological Euler characteristic 12. -/
theorem IsEnriquesSurface.eulerChar_eq_twelve (h : IsEnriquesSurface E X) :
    topologicalEulerChar X = 12 := by
  let : CompactSpace X := h.1.compact
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  simpa [h.2.2] using eulerChar_of_torsion_of_firstBetti_zero h.1.dimension
    (by rw [h.2.2]; decide) h.2.1

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The second Betti number of a K3 surface is 22. -/
theorem IsK3Surface.secondBetti_eq_twentyTwo (h : IsK3Surface E X) : bettiNumber X 2 = 22 :=
  h.eulerChar_eq_twentyFour_iff.mp h.eulerChar_eq_twentyFour

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The second Betti number of an Enriques surface is 10. -/
theorem IsEnriquesSurface.secondBetti_eq_ten (h : IsEnriquesSurface E X) : bettiNumber X 2 = 10 :=
  h.eulerChar_eq_twelve_iff.mp h.eulerChar_eq_twelve

end ComplexGeometry
