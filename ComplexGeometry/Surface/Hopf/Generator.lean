module

import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicOrientation
import ComplexGeometry.Surface.Hopf.Group
public import ComplexGeometry.Analysis.Contraction.CompactContraction
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedCharacter
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.Surface.Hopf.Contraction
import ComplexGeometry.Surface.Hopf.Deck
import ComplexGeometry.Surface.Hopf.Fundamental
import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
import ComplexGeometry.Topology.GroupAction.Proper.CompactRepresentatives
import ComplexGeometry.Topology.PuncturedSpace.PuncturedShell
import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected

/-!
# The generator of a primary Hopf manifold

For compact punctured quotients the unit-ball condition, convergence
on compact subsets and the determinant test are equivalent. A primary
Hopf manifold has a unique contracting generator.
-/

public section

open Function Set Metric Module Subgroup
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y] [CompactSpace Y] [T2Space Y]
  {p : {x : E // x ≠ 0} → Y} (hc : IsCoveringMap p) (hs : Surjective p)
  (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (hd : 2 ≤ finrank ℂ E)

include hc hs in
theorem contractsToZero_iff_puncturedDeckCharacter (g : deck p) :
    ContractsToZero (puncturedDeckExtension hp hd g) ↔ ‖(puncturedDeckCharacter hp hd g : ℂ)‖ < 1 := by
  rw [← puncturedDeckLog_neg_iff hc hs, puncturedDeckLog_apply, ← puncturedDeckCharacter_apply,
    Real.log_neg_iff (norm_pos_iff.mpr (Units.ne_zero _))]

include hc hs in
theorem shrinksUnitBall_iff_contractsToZero_punctured_deck (g : deck p) :
    ShrinksUnitBall (puncturedDeckExtension hp hd g) ↔
      ContractsToZero (puncturedDeckExtension hp hd g) := by
  have := FiniteDimensional.proper ℂ E
  refine ⟨fun h ↦ ?_, ContractsToZero.shrinksUnitBall⟩
  rw [contractsToZero_iff_puncturedDeckCharacter hc hs, puncturedDeckCharacter_apply]
  exact norm_jacobian_lt_one (by omega) (puncturedDeckExtension_differentiable hp hd g)
    (puncturedDeckExtension_zero hp hd g) h

include hc hs hp hd in
theorem finiteIndex_zpowers_punctured_deck_iff (g : deck p) :
    (zpowers g).FiniteIndex ↔ ¬IsOfFinOrder g := by
  constructor
  · intro hi hf
    have := simplyConnectedSpace_punctured hd
    have := ChartedSpace.locallyPathConnectedSpace E {x : E // x ≠ 0}
    have := noncompactSpace_punctured E
    have := infinite_group_of_noncompact_quotient_covering (isQuotientCoveringMap_deck hc hs)
    have : Finite (deck p) := (finite_iff_finite_and_finiteIndex _).mpr ⟨hf.finite_zpowers, hi⟩
    exact _root_.not_finite (deck p)
  intro hn
  have hneg (x : deck p) (h : (puncturedDeckLog hp hd x).toAdd < 0) :
      (zpowers x).FiniteIndex := by
    have := FiniteDimensional.proper ℂ E
    obtain ⟨n, hmap⟩ := ((puncturedDeckLog_neg_iff hc hs hp hd x).mp h).shrinksUnitBall 1 one_pos
    rw [← puncturedDeckExtension_pow] at hmap
    have hi := (contractsToZero_of_trapping_punctured_deck hp hd hc hs hmap).1
    exact finiteIndex_of_le (zpowers_le_of_mem ((zpowers x).pow_mem (mem_zpowers x) n))
  have hne : (puncturedDeckLog hp hd g).toAdd ≠ 0 :=
    fun h ↦ hn ((puncturedDeckLog_eq_one_iff hc hs hp hd g).mp (Multiplicative.toAdd.injective h))
  rcases lt_or_gt_of_ne hne with h | h
  · exact hneg g h
  · rw [← zpowers_inv]
    exact hneg g⁻¹ (by rw [map_inv]; exact neg_neg_of_pos h)

include hc hs in
theorem primary_iff_existsUnique_contracting_generator (y : Y) :
    Nonempty (FundamentalGroup Y y ≃* Multiplicative ℤ) ↔
      ∃! g : deck p, zpowers g = ⊤ ∧ ShrinksUnitBall (puncturedDeckExtension hp hd g) := by
  obtain ⟨e⟩ := fundamentalGroup_punctured_cover hc hs hd y
  simp_rw [shrinksUnitBall_iff_contractsToZero_punctured_deck hc hs,
    ← puncturedDeckLog_neg_iff hc hs]
  constructor
  · rintro ⟨i⟩
    have := isCyclic_of_surjective (i.symm.trans e) (i.symm.trans e).surjective
    obtain ⟨g, hinf, _, _⟩ := exists_trapping_punctured_deck hc hs hp hd
    exact existsUnique_neg_generator _ ⟨g, mt (puncturedDeckLog_eq_one_iff hc hs hp hd g).mp hinf⟩
  · rintro ⟨g, ⟨hg, hn⟩, _⟩
    have hinf : ¬IsOfFinOrder g := fun h ↦ hn.ne (congrArg Multiplicative.toAdd
      ((puncturedDeckLog_eq_one_iff hc hs hp hd g).mpr h))
    obtain ⟨a⟩ := nonempty_zpowers_equiv_int hinf
    rw [hg] at a
    exact ⟨e.trans (Subgroup.topEquiv.symm.trans a)⟩

end ComplexGeometry
