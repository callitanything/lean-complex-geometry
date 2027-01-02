module

import ComplexGeometry.Divisor.Arc.ArcComponentOrder
import ComplexGeometry.AnalyticSet.Arc.ComponentArc
import ComplexGeometry.Divisor.Arc.ArcOrderMap
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection

/-!
# Multiplicities in the removal of a reduced component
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

include hsZ hc in
omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem orderAlong_component_ne_top (i : ↥(analyticComponents E Z)) :
    L.orderAlong s (c i) ≠ ⊤ := by
  apply orderAlong_ne_top_of_eventually_ne_zero (hc i).1
  filter_upwards [(hc i).eventually_notMem] with z hz
  intro hzero
  exact hz (hsZ (c i z) hzero)

include hsZ hZ hc hx in
open scoped Classical in
theorem orderAlong_remove_component
    {A : LineCocycle E M M} {v : A.sections} {j : ↥(analyticComponents E Z)}
    (hv : A.IsReducedSection v j.val) (a : A.Hom L) (ha : a.mapSections v = s)
    (i : ↥(analyticComponents E Z)) :
    (L.orderAlong s (c i)).toNat =
      ((A.homLine L).orderAlong a (c i)).toNat + if i = j then 1 else 0 := by
  have htop := orderAlong_component_ne_top hsZ c hc i
  have hmul := a.orderAlong_mapSections v (hc i).1
  rw [ha] at hmul
  have hvord := hv.orderAlong_component hZ j.property i.property (hc i) (hx i)
  have hvtop : A.orderAlong v (c i) ≠ ⊤ := by
    rw [hvord]
    split_ifs <;> simp
  have hatop : (A.homLine L).orderAlong a (c i) ≠ ⊤ := by
    intro hh
    apply htop
    rw [hmul, hh]
    simp
  rw [hmul, ENat.toNat_add hatop hvtop, hvord]
  by_cases hij : i = j
  · subst j
    simp
  · have hne : i.val ≠ j.val := fun hh ↦ hij (Subtype.ext hh)
    simp [hij, hne]

end LineCocycle

end ComplexGeometry
