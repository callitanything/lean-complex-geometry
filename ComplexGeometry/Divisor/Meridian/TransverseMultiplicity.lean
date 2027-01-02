module

import ComplexGeometry.Divisor.Factorization.ComponentProduct
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.Divisor.Arc.ArcOrder
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Divisor.Arc.ArcComponentOrder
import ComplexGeometry.Divisor.Arc.ArcOrderMap

/-!
# Independence of multiplicity from the choice of transverse arc
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {Z : Set M} (hZ : IsAnalyticHypersurface E Z)
  {L : LineCocycle E M ι} {s : L.sections}
  (hsZ : ∀ x, s.val x = 0 → x ∈ Z)
  (c : ↥(analyticComponents E Z) → ℂ → M)
  (hc : ∀ i, IsTransverseArc E Z (c i)) (hx : ∀ i, c i 0 ∈ i.val)
  [Fintype ↥(analyticComponents E Z)] [PreconnectedSpace M]

include hZ hsZ hc hx

/-- The transverse order through any regular point of a component equals
the order on the chosen test arc through that component. -/
theorem orderAlong_eq_on_component (hs : s ≠ 0) {d : ℂ → M}
    (hd : IsTransverseArc E Z d)
    (j : ↥(analyticComponents E Z)) (hj : d 0 ∈ j.val) :
    L.orderAlong s d = L.orderAlong s (c j) := by
  classical
  choose A v hv using fun i : ↥(analyticComponents E Z) ↦
    (hZ.component i.property).exists_reduced_section
  refine induction_on_components hZ hsZ c hc hx A v hv
    (fun K u ↦ K.orderAlong u d = K.orderAlong u (c j)) ?_ ?_ hs
  · intro κ K u hn
    rw [(orderAlong_eq_zero hd.1).mpr (hn (d 0)),
      (orderAlong_eq_zero (hc j).1).mpr (hn (c j 0))]
  · intro κ K u i a hu ha ih
    rw [← ha, a.orderAlong_mapSections (v i) hd.1,
      a.orderAlong_mapSections (v i) (hc j).1, ih,
      (hv i).orderAlong_component hZ i.property j.property hd hj,
      (hv i).orderAlong_component hZ i.property j.property (hc j) (hx j)]

end LineCocycle

end ComplexGeometry
