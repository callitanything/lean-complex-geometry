module

import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected
import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.Deck
public import TauCeti.Geometry.Manifold.Instances.HopfManifold

/-!
# Fundamental groups of punctured quotients

The covering by the punctured vector space is universal in complex dimension
at least two. In the scalar case the covering group is infinite cyclic.
-/

public section

open Function Module TauCeti
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

theorem nonempty_zpowers_equiv_int {G : Type*} [Group G] {g : G} (hg : ¬IsOfFinOrder g) :
    Nonempty (Subgroup.zpowers g ≃* Multiplicative ℤ) := by
  let f : Multiplicative ℤ →* Subgroup.zpowers g :=
    { toFun := fun k ↦ ⟨g ^ k.toAdd, k.toAdd, rfl⟩
      map_one' := Subtype.ext (zpow_zero g)
      map_mul' := fun a b ↦ Subtype.ext (zpow_add g a.toAdd b.toAdd) }
  have h : Bijective f := by
    refine ⟨fun a b he ↦ Multiplicative.toAdd.injective ?_, fun a ↦ ?_⟩
    · exact injective_zpow_iff_not_isOfFinOrder.mpr hg (congrArg Subtype.val he)
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.property
      exact ⟨Multiplicative.ofAdd k, Subtype.ext hk⟩
  exact ⟨(MulEquiv.ofBijective f h).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E]

theorem fundamentalGroup_punctured_cover {Y : Type*} [TopologicalSpace Y]
    {p : {x : E // x ≠ 0} → Y} (hp : IsCoveringMap p) (hs : Surjective p)
    (hE : 2 ≤ finrank ℂ E) (y : Y) : Nonempty (FundamentalGroup Y y ≃* deck p) := by
  have := simplyConnectedSpace_punctured hE
  have := ChartedSpace.locallyPathConnectedSpace E {x : E // x ≠ 0}
  exact nonempty_fundamentalGroup_equiv_of_quotient (isQuotientCoveringMap_deck hp hs) y

omit [Nontrivial E] in
theorem fundamentalGroup_hopfManifold (c : ℂˣ) [Fact (‖(c : ℂ)‖ ≠ 1)]
    (hE : 2 ≤ finrank ℂ E) (y : HopfManifold E c) :
    Nonempty (FundamentalGroup (HopfManifold E c) y ≃* Multiplicative ℤ) := by
  have := simplyConnectedSpace_punctured hE
  have := FiniteDimensional.proper ℂ E
  have h := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Subgroup.zpowers c) (E := {v : E // v ≠ 0})
  obtain ⟨e⟩ := nonempty_fundamentalGroup_equiv_of_quotient h y
  have hc : ¬IsOfFinOrder c := by
    intro hf
    have hh : IsOfFinOrder (c : ℂ) := orderOf_pos_iff.mp (by rw [orderOf_units]; exact hf.orderOf_pos)
    exact (Fact.out : ‖(c : ℂ)‖ ≠ 1) hh.norm_eq_one
  obtain ⟨a⟩ := nonempty_zpowers_equiv_int hc
  exact ⟨e.trans a⟩

end ComplexGeometry
