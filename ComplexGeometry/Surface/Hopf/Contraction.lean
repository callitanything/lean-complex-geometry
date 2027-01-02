module

import ComplexGeometry.Analysis.Contraction.TrappingContraction
public import ComplexGeometry.Analysis.Contraction.CompactContraction
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedCharacter
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
import ComplexGeometry.Topology.GroupAction.Proper.ProperQuotient
import ComplexGeometry.Topology.PuncturedSpace.PuncturedAction
import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected
import ComplexGeometry.Surface.Hopf.Deck

/-!
# Contracting deck transformations of Hopf manifolds

The trapping property and proper discontinuity give convergence to zero
on all compact subsets of the vector space. The logarithmic character
detects the direction of the contraction.
-/

public section

open Function Set Metric Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {p : {x : E // x ≠ 0} → Y} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
  (hd : 2 ≤ finrank ℂ E)

theorem puncturedDeckExtension_pow (g : deck p) (n : ℕ) :
    ⇑(puncturedDeckExtension hp hd (g ^ n)) = (puncturedDeckExtension hp hd g)^[n] := by
  induction n with
  | zero => rw [pow_zero, map_one]; rfl
  | succ n ih =>
    rw [pow_succ, map_mul, iterate_succ, ← ih]
    rfl

theorem puncturedDeckLog_neg_of_contracts {g : deck p}
    (h : ContractsToZero (puncturedDeckExtension hp hd g)) :
    (puncturedDeckLog hp hd g).toAdd < 0 := by
  have := FiniteDimensional.proper ℂ E
  rw [puncturedDeckLog_apply]
  have hn : jacobian (puncturedDeckExtension hp hd g) 0 ≠ 0 := (puncturedDeckCharacter hp hd g).ne_zero
  exact Real.log_neg (norm_pos_iff.mpr hn) (norm_jacobian_lt_one (by omega)
    (puncturedDeckExtension_differentiable hp hd g)
    (puncturedDeckExtension_zero hp hd g) h.shrinksUnitBall)

variable [T2Space Y] (hc : IsCoveringMap p) (hs : Surjective p)

include hc hs in
theorem contractsToZero_of_trapping_punctured_deck {g : deck p}
    (hb : MapsTo (puncturedDeckExtension hp hd g) (closedBall 0 1) (ball 0 1)) :
    (Subgroup.zpowers g).FiniteIndex ∧ ContractsToZero (puncturedDeckExtension hp hd g) := by
  have := simplyConnectedSpace_punctured hd
  have := ChartedSpace.locallyPathConnectedSpace E {x : E // x ≠ 0}
  have := properlyDiscontinuousSMul_of_quotient_covering (isQuotientCoveringMap_deck hc hs)
  have := FiniteDimensional.trans ℝ ℂ E
  let A := puncturedDeckExtension hp hd g
  have hg (x : {x : E // x ≠ 0}) (hx : ‖x.val‖ ≤ 1) : ‖(g • x).val‖ < 1 := by
    rw [← puncturedDeckExtension_apply hp hd]
    exact mem_ball_zero_iff.mp (hb (mem_closedBall_zero_iff.mpr hx))
  obtain ⟨_, hi, ho⟩ := finiteIndex_zpowers_of_trapping A (puncturedDeckExtension_zero hp hd g)
    (puncturedDeckExtension_apply hp hd g) hg
  have ha := shrinksUnitBall_of_mapsTo (puncturedDeckExtension_differentiable hp hd g)
    (puncturedDeckExtension_zero hp hd g) hb
  refine ⟨hi, contractsToZero_of_trapping A.continuous hb ha ?_⟩
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  let v : {x : E // x ≠ 0} := ⟨x, hx⟩
  obtain ⟨n, hn, _⟩ := ho v
  let k := (-n).toNat
  have hpow : g ^ k * g ^ n = g ^ n.toNat := by
    rw [← zpow_natCast, ← zpow_natCast g n.toNat, ← zpow_add, show (k : ℤ) + n = n.toNat by
      dsimp [k]; omega]
  have hi' : MapsTo A (closedBall 0 1) (closedBall 0 1) := hb.mono Subset.rfl ball_subset_closedBall
  have hm := hi'.iterate k (mem_closedBall_zero_iff.mpr hn)
  change (puncturedDeckExtension hp hd g)^[k] (g ^ n • v).val ∈ _ at hm
  rw [← puncturedDeckExtension_pow, puncturedDeckExtension_apply, ← mul_smul, hpow] at hm
  refine ⟨n.toNat, ?_⟩
  change (puncturedDeckExtension hp hd g)^[n.toNat] v.val ∈ _
  rw [← puncturedDeckExtension_pow, puncturedDeckExtension_apply]
  exact hm

end ComplexGeometry
