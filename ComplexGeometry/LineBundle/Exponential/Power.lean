module

import ComplexGeometry.LineBundle.Exponential.Range
import ComplexGeometry.LineBundle.Chern.Exponent
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Chern.Operations

/-!
# Exponential lifts of positive powers when the second Betti number vanishes
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PicardGroup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] (hb : bettiNumber X 2 = 0)

include hb

/-- The same positive exponent works for every holomorphic line bundle. -/
theorem exists_uniform_exponential_power :
    ∃ n : ℕ, 0 < n ∧ ∀ a : PicardGroup E X,
      ∃ x : holomorphicCohomology E X 1, exponentialClass x = a ^ n := by
  obtain ⟨n, hn, ht⟩ := LineCocycle.exists_uniform_continuouslyTrivial_power E X hb
  refine ⟨n, hn, ?_⟩
  intro a
  obtain ⟨L, rfl⟩ := exists_presentation a
  apply (mem_range_exponentialClass_iff _).mpr
  have hz : (L.power n).firstChern = 0 := (LineCocycle.firstChern_eq_zero_iff _).mpr (ht L)
  have hp : (L.power n).picardClass = L.picardClass ^ n := by
    simpa only [zpow_natCast] using L.picardClass_power n
  rw [← hp, chernClass_picardClass]
  exact hz

theorem exists_nonzero_exponential_power {a : PicardGroup E X} (ha : ¬ IsOfFinOrder a) :
    ∃ (n : ℕ) (_ : 0 < n) (x : holomorphicCohomology E X 1),
      x ≠ 0 ∧ exponentialClass x = a ^ n := by
  obtain ⟨n, hn, h⟩ := exists_uniform_exponential_power (E := E) (X := X) hb
  obtain ⟨x, hx⟩ := h a
  refine ⟨n, hn, x, ?_, hx⟩
  intro hxzero
  subst x
  apply ha
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n, hn, ?_⟩
  exact hx.symm.trans exponentialClass_zero

end PicardGroup

end ComplexGeometry
