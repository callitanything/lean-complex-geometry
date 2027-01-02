module

import ComplexGeometry.Manifold.Canonical.Section.Ratio
public import Mathlib.SetTheory.Cardinal.ENat
public import ComplexGeometry.Manifold.Canonical.Ring.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity

/-!
# Kodaira dimension from the canonical ring

We use the transcendence degree definition of Barth, Hulek, Peters and
Van de Ven, Compact Complex Surfaces, second edition, I §7. The bottom value
represents minus infinity. The codomain also allows an infinite transcendence
degree, so no finiteness theorem is built into the definition.

We prove the first two equivalences of I.7.2 and a test on multiples of any
fixed positive degree. No classification theorem or asymptotic estimate enters.
-/

public noncomputable section

open Algebra Function Module
open scoped ContDiff Manifold ENat

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The Kodaira dimension. On a compact connected complex manifold,
transcendence degree zero means that the canonical ring consists of scalars. -/
@[expose] def kodairaDimension : WithBot ℕ∞ :=
  let t := Cardinal.toENat (trdeg ℂ (canonicalRing E M))
  if t = 0 then ⊥ else ↑(t - 1)

theorem kodairaDimension_eq_bot_iff_trdeg :
    kodairaDimension E M = ⊥ ↔ trdeg ℂ (canonicalRing E M) = 0 := by
  simp [kodairaDimension]

theorem kodairaDimension_le_zero_iff_trdeg :
    kodairaDimension E M ≤ 0 ↔ trdeg ℂ (canonicalRing E M) ≤ 1 := by
  unfold kodairaDimension
  dsimp only
  split
  · next hz =>
      rw [Cardinal.toENat_eq_zero.mp hz]
      simp
  · rw [← WithBot.coe_zero, WithBot.coe_le_coe, nonpos_iff_eq_zero, tsub_eq_zero_iff_le,
      Cardinal.toENat_le_one]

variable {N F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]

/-- An injection of canonical rings is enough, even if it changes degrees. -/
theorem kodairaDimension_le_of_injective (φ : canonicalRing E M →ₐ[ℂ] canonicalRing F N)
    (hφ : Injective φ) : kodairaDimension E M ≤ kodairaDimension F N := by
  have h := Cardinal.toENat.monotone (lift_trdeg_le_of_injective
    (R := ℂ) (A := canonicalRing E M) (A' := canonicalRing F N) φ hφ)
  change Cardinal.toENat _ ≤ Cardinal.toENat _ at h
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h
  unfold kodairaDimension
  dsimp only
  split
  · exact bot_le
  · next hn =>
      split
      · next hz => exact (hn (nonpos_iff_eq_zero.mp (h.trans_eq hz))).elim
      rw [WithBot.coe_le_coe]
      exact tsub_le_tsub_right h 1

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M]

theorem kodairaDimension_eq_bot_iff :
    kodairaDimension E M = ⊥ ↔ ∀ m : ℕ, 0 < m → plurigenus E M m = 0 :=
  (kodairaDimension_eq_bot_iff_trdeg E M).trans (canonicalRing_trdeg_eq_zero_iff E M)

theorem kodairaDimension_eq_bot_iff_ring :
    kodairaDimension E M = ⊥ ↔ canonicalRing E M = ⊥ :=
  (kodairaDimension_eq_bot_iff E M).trans (canonicalRing_eq_bot_iff E M).symm

theorem kodairaDimension_le_zero_iff :
    kodairaDimension E M ≤ 0 ↔ ∀ m : ℕ, 0 < m → plurigenus E M m ≤ 1 :=
  (kodairaDimension_le_zero_iff_trdeg E M).trans (canonicalRing_trdeg_le_one_iff E M)

theorem kodairaDimension_eq_zero_iff :
    kodairaDimension E M = 0 ↔ (∀ m : ℕ, 0 < m → plurigenus E M m ≤ 1) ∧
      ∃ m : ℕ, 0 < m ∧ plurigenus E M m = 1 := by
  have hzero : (0 : WithBot ℕ∞) ≠ ⊥ := WithBot.coe_ne_bot
  constructor
  · intro h
    have hl := (kodairaDimension_le_zero_iff E M).mp h.le
    have hn := (kodairaDimension_eq_bot_iff E M).not.mp (h ▸ hzero)
    push Not at hn
    obtain ⟨m, hm, hm'⟩ := hn
    exact ⟨hl, m, hm, le_antisymm (hl _ hm) (Nat.pos_of_ne_zero hm')⟩
  · rintro ⟨hl, m, hm, hm'⟩
    have hd := (kodairaDimension_le_zero_iff E M).mpr hl
    have hn : kodairaDimension E M ≠ ⊥ := by
      intro h
      exact one_ne_zero (hm'.symm.trans ((kodairaDimension_eq_bot_iff E M).mp h m hm))
    refine hd.antisymm ?_
    generalize kodairaDimension E M = d at *
    cases d with
    | bot => exact (hn rfl).elim
    | coe a => exact WithBot.coe_le_coe.mpr zero_le

theorem kodairaDimension_eq_bot_iff_multiples {d : ℕ} (hd : 0 < d) :
    kodairaDimension E M = ⊥ ↔ ∀ k : ℕ, 0 < k → plurigenus E M (d * k) = 0 :=
  (kodairaDimension_eq_bot_iff E M).trans (plurigenera_eq_zero_iff_multiples E M hd)

theorem kodairaDimension_le_zero_iff_multiples {d : ℕ} (hd : 0 < d) :
    kodairaDimension E M ≤ 0 ↔ ∀ k : ℕ, 0 < k → plurigenus E M (d * k) ≤ 1 :=
  (kodairaDimension_le_zero_iff E M).trans (plurigenera_le_one_iff_multiples E M hd)

theorem kodairaDimension_le_zero_iff_bounded_multiples {d : ℕ} (hd : 0 < d) :
    kodairaDimension E M ≤ 0 ↔
      ∃ B N : ℕ, ∀ k ≥ N, plurigenus E M (d * k) ≤ B := by
  refine ⟨fun h ↦ ⟨1, 1, (kodairaDimension_le_zero_iff_multiples E M hd).mp h⟩, ?_⟩
  exact fun h ↦ (kodairaDimension_le_zero_iff E M).mpr
    (plurigenera_le_one_of_bounded_multiples E M hd h)

theorem kodairaDimension_pos_iff :
    0 < kodairaDimension E M ↔ ∃ m : ℕ, 0 < m ∧ 1 < plurigenus E M m := by
  rw [← not_le, kodairaDimension_le_zero_iff]
  push Not
  rfl

theorem kodairaDimension_eq_zero_of_torsion {d : ℕ} (hd : 0 < d)
    (ht : (d : ℤ) ∈ trivialDegrees E M) : kodairaDimension E M = 0 := by
  refine (kodairaDimension_eq_zero_iff E M).mpr ⟨?_, d, hd, finrank_canonicalPower_of_frame ht⟩
  intro m _
  unfold plurigenus
  rw [finrank_canonicalPower_of_torsion hd ht]
  split <;> trivial

theorem kodairaDimension_eq_zero_of_opposite {d : ℕ} (hd : 0 < d)
    (h : canonicalPower E M (d : ℤ) ≠ ⊥) (h' : canonicalPower E M (-(d : ℤ)) ≠ ⊥) :
    kodairaDimension E M = 0 :=
  kodairaDimension_eq_zero_of_torsion E M hd
    (mem_trivialDegrees_iff_opposite_ne_bot.mpr ⟨h, h'⟩)

end ComplexGeometry
