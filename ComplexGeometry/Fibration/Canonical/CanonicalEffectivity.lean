module

public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.LineBundle.Canonical.Basic

/-!
# Effectivity of a positive canonical power and nonnegative Kodaira dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

omit [FiniteDimensional ℂ E] in
theorem kodairaDimension_nonneg_iff :
    0 ≤ kodairaDimension E X ↔ kodairaDimension E X ≠ ⊥ := by
  generalize kodairaDimension E X = d
  cases d with
  | bot => simp
  | coe n =>
    rw [← WithBot.coe_zero, WithBot.coe_le_coe]
    exact iff_of_true bot_le WithBot.coe_ne_bot

theorem kodairaDimension_ne_bot_iff_exists_section [CompactSpace X] [T2Space X]
    [ConnectedSpace X] : kodairaDimension E X ≠ ⊥ ↔
      ∃ m : ℕ, 0 < m ∧ ∃ s : ((canonicalLine E X).power (m : ℤ)).sections, s ≠ 0 := by
  rw [ne_eq, kodairaDimension_eq_bot_iff]
  push Not
  constructor
  · rintro ⟨m,hm,ht⟩
    obtain ⟨f,hf,hne⟩ := (plurigenus_pos_iff E X m).mp (Nat.pos_of_ne_zero ht)
    exact ⟨m,hm,⟨f,hf⟩,fun h ↦ hne (congrArg Subtype.val h)⟩
  rintro ⟨m,hm,s,hs⟩
  exact ⟨m,hm,((plurigenus_pos_iff E X m).mpr
    ⟨s.val,s.property,fun h ↦ hs (Subtype.ext h)⟩).ne'⟩

end ComplexGeometry
