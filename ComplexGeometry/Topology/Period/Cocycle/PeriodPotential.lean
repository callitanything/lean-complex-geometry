module

import ComplexGeometry.Topology.Period.Cocycle.PeriodBoundary
import ComplexGeometry.Topology.Betti.BettiCharacter
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Period.Extension.LocalVanishing
import ComplexGeometry.Topology.Connectedness.TraceConnected
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Periods represented on a discrete covering
-/

@[expose] public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

universe u v

variable {R : Type v} [AddCommGroup R]

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A character computed by endpoint differences on a covering.
The chosen covering need not be connected. -/
def HasPeriodPotential (L : FirstHomology X →+ R) : Prop :=
  ∃ (T : Type (max u v)) (_ : TopologicalSpace T) (G : Type v) (_ : Group G)
    (_ : MulAction G T) (p : T → X) (hp : IsQuotientCoveringMap p G) (v : T → R),
    IsCoverPeriod hp.isCoveringMap v L ∧ ∀ g : G, ∃ r : R, ∀ t, v (g • t) = r + v t

theorem HasPeriodPotential.exists_extension {U : Set X} {L : FirstHomology U →+ R}
    [PathConnectedSpace X] [LocallyPathConnectedSpace U] (h : HasPeriodPotential L)
    (ht : HasConnectedTrace U) (hz : LocallyZeroPeriod U L) :
    ∃ M : FirstHomology X →+ R, HasPeriodPotential M ∧ M.comp (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = L := by
  have := ht.pathConnected
  obtain ⟨_, _, _, _, _, _, hp, _, hl, hv⟩ := h
  obtain ⟨D, b, M, hM, he⟩ := hl.exists_extension_cocycle hp hv ht hz
  exact ⟨M, ⟨D.Total, inferInstance, DiscreteShift R, inferInstance, inferInstance, D.proj, D.quotient,
    D.potential b, hM, fun g ↦ ⟨_, D.potential_smul b g⟩⟩, he⟩

theorem HasPeriodPotential.locallyZero_of_complement {U : Set X} {L : FirstHomology U →+ R}
    (h : HasPeriodPotential L) (ho : IsOpen U)
    (hz : ∀ x ∉ U, ∃ V ∈ 𝓝 x, ∀ z : U, ∀ γ : Path z z, (∀ t, (γ t).val ∈ V) →
      L (hurewicz z (.of (.mk γ))).toAdd = 0) : LocallyZeroPeriod U L := by
  obtain ⟨_, _, _, _, _, _, hp, _, hl, _⟩ := h
  exact hl.locallyZero_of_complement hp.surjective ho hz

/-- Extension of all characters with covering potentials. Keeping this
property on the extension makes successive inclusions composable. -/
def ExtendsPeriods (j : C(X, Y)) : Prop :=
  ∀ L : FirstHomology X →+ ℝ, HasPeriodPotential L →
    ∃ M : FirstHomology Y →+ ℝ, HasPeriodPotential M ∧ M.comp (FirstHomology.map j) = L

namespace ExtendsPeriods

theorem comp {i : C(X, Y)} {j : C(Y, Z)} (hj : ExtendsPeriods j) (hi : ExtendsPeriods i) :
    ExtendsPeriods (j.comp i) := by
  intro L hL
  obtain ⟨M, hM, rfl⟩ := hi L hL
  obtain ⟨N, hN, rfl⟩ := hj M hM
  exact ⟨N, hN, AddMonoidHom.ext fun a ↦ congrArg N (FirstHomology.map_comp i j a)⟩

theorem id (X : Type u) [TopologicalSpace X] : ExtendsPeriods (ContinuousMap.id X) := by
  intro L hL
  exact ⟨L, hL, AddMonoidHom.ext fun a ↦ congrArg L (FirstHomology.map_id a)⟩

theorem firstBettiNumber_pos {j : C(X, Y)} (h : ExtendsPeriods j)
    {L : FirstHomology X →+ ℝ} (hl : HasPeriodPotential L) (hn : L ≠ 0) :
    0 < firstBettiNumber Y := by
  obtain ⟨M, _, he⟩ := h L hl
  refine firstBettiNumber_pos_of_character (L := M) fun hm ↦ hn ?_
  rw [← he, hm]
  rfl

end ExtendsPeriods

end ComplexGeometry
