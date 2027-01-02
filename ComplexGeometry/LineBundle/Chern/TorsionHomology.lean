module

import ComplexGeometry.LineBundle.Root.Component.Order
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Torsion line bundles detected by integral first homology

A frame in the least positive trivial degree gives a cyclic quotient of
exactly that order. The construction works on a noncompact base as well.
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [ConnectedSpace M]

namespace LineCocycle.IsTorsion

variable {L : LineCocycle E M ι} (h : L.IsTorsion)

include h

theorem exists_firstHomology_monodromy :
    ∃ χ : Multiplicative (FirstHomology M) →* rootsOfUnity (orderOf L.picardClass) ℂ,
      Surjective χ := by
  have hn : 0 < orderOf L.picardClass := orderOf_pos_iff.mpr (L.isTorsion_iff_isOfFinOrder.mp h)
  obtain ⟨s, hs⟩ := (L.isTrivial_natPower_iff _).mpr (dvd_refl _)
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  obtain ⟨a, _⟩ := LineCocycle.Root.surjective_base (s := s) (hn := hn) (hs := hs) y
  obtain ⟨χ, hχ, _⟩ := a.exists_component_monodromy
  have htop := a.componentGroup_eq_top_of_orderOf rfl
  have hsub : Surjective (a.componentGroup.subtype) := by
    intro g
    refine ⟨⟨g, ?_⟩, rfl⟩
    rw [htop]
    trivial
  exact ⟨a.componentGroup.subtype.comp χ, hsub.comp hχ⟩

theorem exists_firstHomology_zmod :
    ∃ χ : FirstHomology M →+ ZMod (orderOf L.picardClass), Surjective χ := by
  obtain ⟨χ, hχ⟩ := h.exists_firstHomology_monodromy
  have hn : 0 < orderOf L.picardClass := orderOf_pos_iff.mpr (L.isTorsion_iff_isOfFinOrder.mp h)
  let : NeZero (orderOf L.picardClass) := ⟨hn.ne'⟩
  let e : rootsOfUnity (orderOf L.picardClass) ℂ ≃* Multiplicative (ZMod (orderOf L.picardClass)) := by
    have he := (zmodCyclicMulEquiv (inferInstance : IsCyclic (rootsOfUnity (orderOf L.picardClass) ℂ))).symm
    rw [Complex.card_rootsOfUnity] at he
    exact he
  exact ⟨(e.toMonoidHom.comp χ).toAdditiveRight, e.surjective.comp hχ⟩

theorem orderOf_dvd_card_firstHomology :
    orderOf L.picardClass ∣ Nat.card (FirstHomology M) := by
  obtain ⟨χ, hχ⟩ := h.exists_firstHomology_monodromy
  have hn : 0 < orderOf L.picardClass := orderOf_pos_iff.mpr (L.isTorsion_iff_isOfFinOrder.mp h)
  let : NeZero (orderOf L.picardClass) := ⟨hn.ne'⟩
  rw [← Complex.card_rootsOfUnity (orderOf L.picardClass)]
  change _ ∣ Nat.card (Multiplicative (FirstHomology M))
  exact Subgroup.card_dvd_of_surjective hχ

theorem orderOf_dvd_exponent_firstHomology :
    orderOf L.picardClass ∣ AddMonoid.exponent (FirstHomology M) := by
  obtain ⟨χ, hχ⟩ := h.exists_firstHomology_monodromy
  have hn : 0 < orderOf L.picardClass := orderOf_pos_iff.mpr (L.isTorsion_iff_isOfFinOrder.mp h)
  let : NeZero (orderOf L.picardClass) := ⟨hn.ne'⟩
  have he := MonoidHom.exponent_dvd hχ
  rw [IsCyclic.exponent_eq_card, Complex.card_rootsOfUnity, Monoid.exponent_multiplicative] at he
  exact he

theorem isTrivial_of_subsingleton_firstHomology [Subsingleton (FirstHomology M)] :
    L.IsTrivial := by
  apply L.isTrivial_iff_orderOf_eq_one.mpr
  apply Nat.dvd_one.mp
  simpa using h.orderOf_dvd_card_firstHomology

theorem isTrivial_of_simplyConnected [SimplyConnectedSpace M] : L.IsTrivial := by
  let : Subsingleton (FirstHomology M) := subsingleton_firstHomology_of_simplyConnected M
  exact h.isTrivial_of_subsingleton_firstHomology

end LineCocycle.IsTorsion

variable (E M) [FiniteDimensional ℂ E]

theorem exists_canonical_homology_zmod (h : 0 < canonicalOrder E M) :
    ∃ χ : FirstHomology M →+ ZMod (canonicalOrder E M), Surjective χ := by
  have ht := (isTorsion_canonicalLine_iff E M).mpr h
  have he := orderOf_canonicalLine E M
  exact he ▸ ht.exists_firstHomology_zmod

theorem canonicalOrder_dvd_exponent_firstHomology (h : 0 < canonicalOrder E M) :
    canonicalOrder E M ∣ AddMonoid.exponent (FirstHomology M) := by
  have ht := (isTorsion_canonicalLine_iff E M).mpr h
  simpa [orderOf_canonicalLine E M] using ht.orderOf_dvd_exponent_firstHomology

end ComplexGeometry
