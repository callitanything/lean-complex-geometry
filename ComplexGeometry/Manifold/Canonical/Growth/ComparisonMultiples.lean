module

import ComplexGeometry.Manifold.Canonical.Growth.GrowthCriterion
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension

/-!
# Comparing Kodaira dimensions on two progressions of degrees
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F : Type} {X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  [T2Space X] [T2Space Y]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]

/-- The two arithmetic progressions can have different positive steps.
The comparison only needs to see the indicated multiples. -/
theorem kodairaDimension_le_of_plurigenus_le_multiples {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ n, plurigenus E X (r * n) ≤ plurigenus F Y (s * n)) :
    kodairaDimension E X ≤ kodairaDimension F Y := by
  by_cases hb : kodairaDimension E X = ⊥
  · exact hb.le.trans bot_le
  obtain ⟨k, _, hk⟩ := exists_nat_kodairaDimension E X hb
  obtain ⟨d,hd,hb⟩ := (nat_le_kodairaDimension_iff_lower_multiples E X k).mp hk.ge
  rw [hk]
  refine (nat_le_kodairaDimension_iff_lower_multiples F Y k).mpr ⟨s * d, mul_pos hs hd, ?_⟩
  intro n
  calc
    _ ≤ (r * n + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.le_mul_of_pos_left n hr) 1) _
    _ ≤ plurigenus E X (d * (r * n)) := hb _
    _ = plurigenus E X (r * (d * n)) := by rw [mul_left_comm]
    _ ≤ plurigenus F Y (s * (d * n)) := h _
    _ = _ := by rw [mul_assoc]

theorem kodairaDimension_eq_of_plurigenus_eq_multiples {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ n, plurigenus E X (r * n) = plurigenus F Y (s * n)) :
    kodairaDimension E X = kodairaDimension F Y :=
  le_antisymm (kodairaDimension_le_of_plurigenus_le_multiples hr hs (fun n ↦ (h n).le))
    (kodairaDimension_le_of_plurigenus_le_multiples hs hr (fun n ↦ (h n).ge))

end ComplexGeometry
