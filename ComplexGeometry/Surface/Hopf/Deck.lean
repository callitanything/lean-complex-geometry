module

import ComplexGeometry.Surface.Hopf.Fundamental
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedCharacter
import ComplexGeometry.Topology.PuncturedSpace.PuncturedAction
import ComplexGeometry.Topology.GroupAction.Proper.ProperQuotient
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
import ComplexGeometry.Topology.GroupAction.Proper.CompactRepresentatives
import ComplexGeometry.Topology.PuncturedSpace.PuncturedShell
import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected

/-!
# The deck group of a Hopf manifold

In complex dimension at least two, compactness of the base forces the
covering group to be infinite. The extension across the puncture and a
compact shell supply an infinite cyclic subgroup of finite index.
-/

public section

open Function Set Module Metric
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y] [CompactSpace Y] [T2Space Y]
  {p : {x : E // x ≠ 0} → Y} (hc : IsCoveringMap p) (hs : Surjective p)
  (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
  (hd : 2 ≤ finrank ℂ E)

include hc hs in
theorem exists_trapping_punctured_deck :
    ∃ g : deck p, ¬IsOfFinOrder g ∧ (Subgroup.zpowers g).FiniteIndex ∧
      MapsTo (puncturedDeckExtension hp hd g) (closedBall 0 1) (ball 0 1) := by
  have := simplyConnectedSpace_punctured hd
  have := ChartedSpace.locallyPathConnectedSpace E {x : E // x ≠ 0}
  have hq := isQuotientCoveringMap_deck hc hs
  have := FiniteDimensional.trans ℝ ℂ E
  have hr : 2 ≤ finrank ℝ E := by
    rw [← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    omega
  have := noncompactSpace_punctured E
  have := infinite_group_of_noncompact_quotient_covering hq
  have := properlyDiscontinuousSMul_of_quotient_covering hq
  obtain ⟨g, hg⟩ := exists_trapping_element (G := deck p) hr (fun g ↦
    ⟨puncturedDeckExtension hp hd g, puncturedDeckExtension_zero hp hd g,
      puncturedDeckExtension_apply hp hd g⟩)
  obtain ⟨hinf, hi, _⟩ := finiteIndex_zpowers_of_trapping _ (puncturedDeckExtension_zero hp hd g)
    (puncturedDeckExtension_apply hp hd g) hg
  refine ⟨g, hinf, hi, ?_⟩
  intro x hx
  by_cases he : x = 0
  · simp [he]
  · let v : {x : E // x ≠ 0} := ⟨x, he⟩
    change puncturedDeckExtension hp hd g v.val ∈ _
    rw [puncturedDeckExtension_apply]
    exact mem_ball_zero_iff.mpr (hg v (mem_closedBall_zero_iff.mp hx))

include hd in
theorem HasPuncturedCover.exists_infinite_cyclic_finiteIndex (h : HasPuncturedCover E Y)
    (y : Y) : ∃ H : Subgroup (FundamentalGroup Y y), H.FiniteIndex ∧
      Nonempty (H ≃* Multiplicative ℤ) := by
  obtain ⟨p, hc, hs, hp⟩ := h
  obtain ⟨g, hinf, hi, _⟩ := exists_trapping_punctured_deck hc hs hp hd
  obtain ⟨e⟩ := fundamentalGroup_punctured_cover hc hs hd y
  obtain ⟨j⟩ := nonempty_zpowers_equiv_int hinf
  let H := Subgroup.zpowers g
  refine ⟨H.map e.symm.toMonoidHom, ?_,
    ⟨(H.equivMapOfInjective _ e.symm.injective).symm.trans j⟩⟩
  exact Subgroup.FiniteIndex.map_of_surjective H e.symm.surjective

include hd in
theorem HasPuncturedCover.isVirtuallyCyclic (h : HasPuncturedCover E Y) (y : Y) :
    Group.IsVirtuallyCyclic (FundamentalGroup Y y) := by
  obtain ⟨H, hi, ⟨e⟩⟩ := h.exists_infinite_cyclic_finiteIndex hd y
  exact ⟨H, isCyclic_of_injective e.toMonoidHom e.injective, hi⟩

end ComplexGeometry
