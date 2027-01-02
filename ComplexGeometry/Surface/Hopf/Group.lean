module

import ComplexGeometry.Surface.Hopf.Contraction
import ComplexGeometry.Algebra.Character.CharacterSign
import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicCharacter
public import ComplexGeometry.Analysis.Contraction.CompactContraction
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedCharacter
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import ComplexGeometry.Surface.Hopf.Deck
import ComplexGeometry.Surface.Hopf.Fundamental

/-!
# The logarithmic character of the Hopf covering group

It vanishes exactly on the finite-order elements. Its sign distinguishes
the contractions from their inverses. The group admits a surjection to
the integers with finite kernel and contains a central contraction.
-/

public section

open Function Set Module Metric
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y] [CompactSpace Y] [T2Space Y]
  {p : {x : E // x ≠ 0} → Y} (hc : IsCoveringMap p) (hs : Surjective p)
  (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (hd : 2 ≤ finrank ℂ E)

include hc hs in
theorem puncturedDeckLog_neg_iff (x : deck p) :
    (puncturedDeckLog hp hd x).toAdd < 0 ↔ ContractsToZero (puncturedDeckExtension hp hd x) := by
  refine ⟨fun hx ↦ ?_, puncturedDeckLog_neg_of_contracts hp hd⟩
  obtain ⟨g, _, hi, hb⟩ := exists_trapping_punctured_deck hc hs hp hd
  have hg := (contractsToZero_of_trapping_punctured_deck hp hd hc hs hb).2
  obtain ⟨m, n, hm, hn, he⟩ := exists_pow_eq_pow_of_character_neg hi (puncturedDeckLog hp hd)
    (puncturedDeckLog_neg_of_contracts hp hd hg) hx
  apply contractsToZero_of_iterate (puncturedDeckExtension hp hd x).continuous hn
  rw [← puncturedDeckExtension_pow, ← he, puncturedDeckExtension_pow]
  exact hg.iterate hm

include hc hs in
theorem exists_central_trapping_punctured_deck :
    ∃ g : deck p, g ∈ Subgroup.center (deck p) ∧ ¬IsOfFinOrder g ∧
      (Subgroup.zpowers g).FiniteIndex ∧ ContractsToZero (puncturedDeckExtension hp hd g) := by
  obtain ⟨g, hinf, hi, hb⟩ := exists_trapping_punctured_deck hc hs hp hd
  have hg := (contractsToZero_of_trapping_punctured_deck hp hd hc hs hb).2
  have hne : puncturedDeckLog hp hd g ≠ 1 :=
    fun he ↦ (puncturedDeckLog_neg_of_contracts hp hd hg).ne (congrArg Multiplicative.toAdd he)
  obtain ⟨n, hn, hc'⟩ := exists_pow_central_of_finiteIndex_zpowers hi _ hne
  have hb' : MapsTo (puncturedDeckExtension hp hd (g ^ n)) (closedBall 0 1) (ball 0 1) := by
    rw [puncturedDeckExtension_pow]
    have hh := hb.mono Subset.rfl ball_subset_closedBall
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ']
    exact hb.comp (hh.iterate k)
  exact ⟨g ^ n, Subgroup.mem_center_iff.mpr hc', fun h ↦ hinf (h.of_pow hn.ne'),
    contractsToZero_of_trapping_punctured_deck hp hd hc hs hb'⟩

include hc hs in
theorem puncturedDeckLog_eq_one_iff (x : deck p) :
    puncturedDeckLog hp hd x = 1 ↔ IsOfFinOrder x := by
  obtain ⟨g, _, _, hi, hg⟩ := exists_central_trapping_punctured_deck hc hs hp hd
  refine character_eq_one_iff_of_finiteIndex_zpowers hi _ ?_ _
  exact fun he ↦ (puncturedDeckLog_neg_of_contracts hp hd hg).ne (congrArg Multiplicative.toAdd he)

include hc hs in
theorem exists_punctured_deck_surjection :
    ∃ f : deck p →* Multiplicative ℤ, Surjective f ∧ Finite f.ker ∧
      ∀ x, f x = 1 ↔ puncturedDeckLog hp hd x = 1 := by
  obtain ⟨g, _, hinf, hi, _⟩ := exists_central_trapping_punctured_deck hc hs hp hd
  exact exists_surjective_int_of_finiteIndex_zpowers hi _ (mt
    (puncturedDeckLog_eq_one_iff hc hs hp hd g).mp hinf)

include hd in
theorem HasPuncturedCover.exists_surjective_int (h : HasPuncturedCover E Y) (y : Y) :
    ∃ f : FundamentalGroup Y y →* Multiplicative ℤ, Surjective f ∧ Finite f.ker ∧
      ∀ x, f x = 1 ↔ IsOfFinOrder x := by
  obtain ⟨p, hc, hs, hp⟩ := h
  obtain ⟨e⟩ := fundamentalGroup_punctured_cover hc hs hd y
  obtain ⟨f, hf, hfin, he⟩ := exists_punctured_deck_surjection hc hs hp hd
  let u := f.comp e.toMonoidHom
  refine ⟨u, hf.comp e.surjective, ?_, fun x ↦ ?_⟩
  · let i : u.ker → f.ker := fun x ↦ ⟨e x.val, x.property⟩
    exact Finite.of_injective i fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab))
  · change f (e x) = 1 ↔ _
    rw [he, puncturedDeckLog_eq_one_iff hc hs hp hd]
    rw [← orderOf_pos_iff, ← orderOf_pos_iff, e.orderOf_eq]

end ComplexGeometry
