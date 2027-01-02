module

import ComplexGeometry.Surface.Bielliptic.Presentation.ProductCover
import ComplexGeometry.Algebra.Lattice.Complex.Overlattice
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
import ComplexGeometry.Topology.Covering.Deck.CoverTower
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The universal covering group of a bi-elliptic product quotient

A transformation of the product cover lifts to a rotation and a
translation on the plane. All lifts of the same transformation differ
by a product period.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.BiellipticData

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y}

namespace IsPresentation

variable (h : d.IsPresentation E π)

include h

theorem universal :
    IsQuotientCoveringMap (π ∘ d.project) (deck (π ∘ d.project)) :=
  isQuotientCoveringMap_comp_deck (isCoveringMap_translationProjection d.lattice)
    h.cover.1 Quotient.mk_surjective h.surjective

theorem proj_transform (k l : ℕ) (w : d.lattice) (x : ℂ × ℂ) :
    (π ∘ d.project) (d.transform k l x + w.val) = (π ∘ d.project) x := by
  symm
  apply (h.orbits _ _).mpr
  exact ⟨k, l, by simp⟩

theorem deck_transform_iff (g : deck (π ∘ d.project)) (k l : ℕ) (w : d.lattice) :
    (∀ x : ℂ × ℂ, g • x = d.transform k l x + w.val) ↔
      g • (0 : ℂ × ℂ) = d.transform k l 0 + w.val := by
  refine ⟨fun h ↦ h 0, fun h₀ ↦ ?_⟩
  have hc : Continuous (fun x : ℂ × ℂ ↦ d.transform k l x + w.val) := by
    unfold transform
    fun_prop
  exact congrFun (h.universal.isCoveringMap.eq_of_comp_eq (continuous_const_smul g)
    hc ((deck.comp_eq g).trans (funext (h.proj_transform k l w)).symm) 0 h₀)

theorem exists_deck_transform (k l : ℕ) (w : d.lattice) :
    ∃ g : deck (π ∘ d.project), ∀ x : ℂ × ℂ, g • x = d.transform k l x + w.val := by
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient h.universal 0 _
    (h.proj_transform k l w 0).symm
  exact ⟨g, (h.deck_transform_iff g k l w).mpr hg⟩

theorem deck_transform (g : deck (π ∘ d.project)) :
    ∃ (k l : ℕ) (w : d.lattice), ∀ x : ℂ × ℂ, g • x = d.transform k l x + w.val := by
  obtain ⟨k, l, hm⟩ := (h.orbits 0 (g • (0 : ℂ × ℂ))).mp (deck.proj_smul g 0).symm
  let w : d.lattice := ⟨_, d.lattice.neg_mem hm⟩
  refine ⟨k, l, w, (h.deck_transform_iff g k l w).mpr ?_⟩
  simp [w]

theorem fst_smul (g : deck (π ∘ d.project)) (x : ℂ × ℂ) :
    (g • x).1 = x.1 + (g • (0 : ℂ × ℂ)).1 := by
  obtain ⟨k, l, w, hg⟩ := h.deck_transform g
  simp [hg, transform, add_assoc]

theorem vertical_iff (z w w' : ℂ) :
    (π ∘ d.project) (z, w) = (π ∘ d.project) (z, w') ↔ w - w' ∈ d.fiber := by
  constructor
  · intro he
    obtain ⟨k, l, hk⟩ := (h.orbits (z, w) (z, w')).mp he
    simp only [transform, lattice, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub,
      add_assoc, add_sub_cancel_left, d.independent] at hk
    have hu := (d.fiber_faithful k l).mpr hk.1 w
    simpa using d.fiber.sub_mem hk.2 hu
  · intro he
    apply congrArg π
    apply (translationProjection_eq_iff d.lattice).mpr
    exact ⟨by change z - z ∈ d.base; simp, he⟩

theorem horizontal_lattice :
    ∃ _ : DiscreteTopology (horizontalPeriods (π ∘ d.project)),
      IsZLattice ℝ (horizontalPeriods (π ∘ d.project)) := by
  refine isZLattice_of_bounded_denominators d.base _ ?_ (Nat.mul_pos
    (Nat.zero_lt_of_lt d.nontrivial) d.positive) ?_
  · intro a ha
    refine mem_horizontalPeriods_of_shift (f := id) surjective_id ?_
    intro z w
    apply congrArg π
    apply (translationProjection_eq_iff d.lattice).mpr
    simpa [lattice, Submodule.mem_prod] using ha
  · intro a ha
    obtain ⟨w, hw⟩ := exists_shift_of_mem_horizontalPeriods ha
    obtain ⟨k, l, hk⟩ := (h.orbits 0 (a, w)).mp hw.symm
    have hh : k • d.b + l • d.u - a ∈ d.base := by
      have hh : (d.transform k l 0 - (a, w)).1 ∈ d.base := hk.1
      simpa only [transform, Prod.fst_sub, Prod.fst_zero, zero_add] using hh
    have hb := (d.independent (n * m * k) (n * m * l)).mpr
      ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
    rw [mul_smul (n * m) k, mul_smul (n * m) l, ← smul_add] at hb
    have hv : (n * m) • (k • d.b + l • d.u - a) ∈ d.base := d.base.nsmul_mem hh _
    rw [smul_sub] at hv
    simpa only [sub_sub_cancel] using d.base.sub_mem hb hv

end IsPresentation

end ComplexGeometry.BiellipticData
