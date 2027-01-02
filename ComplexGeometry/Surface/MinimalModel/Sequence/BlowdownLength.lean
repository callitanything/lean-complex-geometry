module

import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownBetti
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Topology.Betti.BettiDuality
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import TauCeti.Geometry.Manifold.Complex.FiniteCWType

/-!
# Length of a sequence of point blow-downs

On a compact surface the difference of the second Betti numbers determines
the number of steps independently of the chosen sequence.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsBlowdownSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]

variable [hx : CompactSpace X] {p : X → Y} {n : ℕ} (h : IsBlowdownSequence E n p)

include h

theorem bettiNumbers :
    firstBettiNumber X = firstBettiNumber Y ∧ bettiNumber X 2 = bettiNumber Y 2 + n := by
  induction h generalizing hx with
  | equiv φ =>
    exact ⟨bettiNumber_eq_of_homeomorph φ.toHomeomorph 1,
      by simpa using bettiNumber_eq_of_homeomorph φ.toHomeomorph 2⟩
  | step hp _ ih =>
    have hm := hp.isModificationOffFinite
    let := hm.surjective.compactSpace hm.holomorphic.continuous
    obtain ⟨ha,hb⟩ := hp.bettiNumbers
    obtain ⟨hc,hd⟩ := ih
    exact ⟨ha.trans hc,by rw [hb,hd,Nat.cast_succ,add_assoc]⟩

theorem length_eq :
    (bettiNumber X 2).toNat = (bettiNumber Y 2).toNat + n := by
  let := h.surjective.compactSpace h.holomorphic.continuous
  let := TauCeti.ComplexManifold.finiteCWType Y 𝓘(ℂ,E) (n := ∞) (by simp)
  rw [h.bettiNumbers.2,ENat.toNat_add (bettiNumber_ne_top_of_finiteCW _ _)
    (ENat.natCast_ne_top _),ENat.toNat_natCast]

theorem length_le : n ≤ (bettiNumber X 2).toNat :=
  h.length_eq.symm ▸ Nat.le_add_left _ _

theorem length_unique {m : ℕ} {q : X → Y} (h' : IsBlowdownSequence E m q) : n = m :=
  Nat.add_left_cancel (h.length_eq.symm.trans h'.length_eq)

theorem exists_equiv_of_bettiNumber_eq (hb : bettiNumber X 2 = bettiNumber Y 2) :
    ∃ φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y, (φ : X → Y) = p := by
  have hl := h.length_eq
  rw [hb] at hl
  have hn : n = 0 := by omega
  subst n
  exact h.exists_equiv_of_zero

end IsBlowdownSequence

end ComplexGeometry
