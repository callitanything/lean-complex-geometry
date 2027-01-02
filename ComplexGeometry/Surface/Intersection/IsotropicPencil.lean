module

import ComplexGeometry.Surface.Intersection.ZeroMovingSquare
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.MovingDenominator
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Removing the common factor from two sections when the square vanishes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
  {S : Set M} {d : finrank ℂ E = 2}
variable [ConnectedSpace M]

/-- Removing the common factor from any independent pair gives a base
point free pencil. The whole factor is retained as a morphism. -/
theorem IsNefOnCurves.exists_free_pencil (h : L.IsNefOnCurves d)
    (hz : L.intersectionNumber d L = 0) {u : L.sections} (hs : s ≠ 0)
    (hn : ∀ c : ℂ, u ≠ c • s) :
    ∃ (A : LineCocycle E M M) (p q : A.sections) (b : A.Hom L),
      b.mapSections q = s ∧ b.mapSections p = u ∧
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
      A.intersectionNumber d A = 0 ∧ A.intersectionNumber d (A.homLine L) = 0 ∧
      (A.homLine L).intersectionNumber d (A.homLine L) = 0 := by
  have hd := L.dense_nonzero hs
  obtain ⟨A, p, q, b, hb, hu, _, hq, hf, ha⟩ := exists_pencil_factor d hd u
  have hi := ha.fixed_part_intersections h hd (s := q) ⟨b, hb⟩ hz
  have he := (intersectionNumber_eq_zero_iff d hq hf).mp hi.1
  refine ⟨A, p, q, b, hb, hu, ?_, ?_, ?_, hi⟩
  · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Set.eq_empty_iff_forall_notMem.mp he x ⟨hx.2, hx.1⟩
  · intro hq'
    exact hs (hb.symm.trans (by rw [hq', map_zero]))
  · intro c hc
    apply hn c
    rw [← hb, ← hu, hc]
    exact (b.mapSections.restrictScalars ℂ).map_smul c q

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem exists_independent_sections_of_one_lt_finrank (h : 1 < finrank ℂ L.sections) :
    ∃ s t : L.sections, t ≠ 0 ∧ ∀ c : ℂ, s ≠ c • t := by
  have := nontrivial_of_finrank_pos (zero_lt_one.trans h)
  obtain ⟨t, ht⟩ := exists_ne (0 : L.sections)
  by_contra! hn
  have he : finrank ℂ L.sections = 1 := (finrank_eq_one_iff_of_ne_zero' t ht).mpr
    fun s ↦ by
      obtain ⟨c, hc⟩ := hn s t ht
      exact ⟨c, hc.symm⟩
  exact h.ne he.symm

end ComplexGeometry.LineCocycle
