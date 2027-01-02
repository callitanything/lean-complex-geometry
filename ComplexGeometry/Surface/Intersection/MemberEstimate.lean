module

import ComplexGeometry.Surface.Intersection.Length.RestrictionBound
import ComplexGeometry.Divisor.Structure.RestrictionBound
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Structure.SectionIncrement
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.ProperPencil

/-!
# An upper estimate by the degree against a moving divisor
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
variable (d : finrank ℂ E = 2)
variable [ConnectedSpace M] {u : L.sections} (hs : s ≠ 0) (hf : (commonZeros s u).Finite)

theorem IsNefOnCurves.finrank_zero_of_neg {d : finrank ℂ E = 2}
    (h : L.IsNefOnCurves d) (hn : L.intersectionNumber d K < 0) : finrank ℂ K.sections = 0 := by
  by_contra hg
  have := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hg)
  obtain ⟨t, ht⟩ := exists_ne (0 : K.sections)
  exact hn.not_ge (h.intersection_nonneg (K.dense_nonzero ht))

include d hs hf

theorem exists_member_meeting_properly (ht : t ≠ 0) :
    ∃ v : L.sections, v ≠ 0 ∧ (commonZeros v t).Finite := by
  have hD := IsCompactDivisor.of_dense (K.dense_nonzero ht)
  have hg : ∀ x ∉ commonZeros s u, ∃ v : L.sections, v.val x ≠ 0 := by
    intro x hx
    by_cases h : s.val x = 0
    · exact ⟨u, fun e ↦ hx ⟨h, e⟩⟩
    exact ⟨s, h⟩
  obtain ⟨v, hv⟩ := hD.exists_finite_commonZeros_of_generated d hf hg
  by_cases he : v = 0
  · exact ⟨s, hs, hv.subset fun x hx ↦ ⟨hx.2, by rw [he]; rfl⟩⟩
  exact ⟨v, he, hv.subset fun _ hx ↦ ⟨hx.2, hx.1⟩⟩

/-- The member may depend on the section of the other line. The bound
depends only on the two lines. -/
theorem finrank_le_subtract_member (ht : t ≠ 0) :
    (finrank ℂ K.sections : ℤ) ≤ finrank ℂ (L.homLine K).sections +
      (1 + finrank ℂ ((L.power (-1)).cohomology 1)) + L.intersectionNumber d K := by
  obtain ⟨v, hv, hvt⟩ := exists_member_meeting_properly d hs hf ht
  have hd := L.dense_nonzero hv
  have h₁ := finrank_sections_le_add_divisor K hd
  have h₂ := finrank_divisorModule_le_add_intersection d hd hvt
  have h₃ := finrank_divisorStructure_zero_le hd
  omega

end ComplexGeometry.LineCocycle
