module

public import ComplexGeometry.Surface.Inoue.Group.Marking
public import Mathlib.Data.Set.Card

/-!
# A finite choice of horizontal actions for a marked group

There are at most two orientations of the dilation quotient.
In each orientation the choice of a half-plane gives at most two
classes under positive affine changes of coordinate.
-/

@[expose] public section

open Function Set

namespace ComplexGeometry

open RealUpperAffine

variable {G : Type*} [Group G]

/-- A finite list of possible affine monodromies. Only the listed actions
which are actually realized need occur on a given family. -/
def CoversInoueActions (S : Set (G →* RealUpperAffine)) (A : Set (G →* RealUpperAffine)) : Prop :=
  (∀ ρ ∈ S, HasExpansion ρ ∧ HasTranslation ρ) ∧
  ∀ σ ∈ A, ∃ ρ ∈ S, PositivelyConjugate ρ σ

private theorem exists_two_actions (g : G) :
    ∃ S : Set (G →* RealUpperAffine), S.Finite ∧ S.ncard ≤ 2 ∧
      CoversInoueActions S {σ | IsInoueAction σ ∧ 1 < (σ g).a} := by
  let A := {σ : G →* RealUpperAffine | IsInoueAction σ ∧ 1 < (σ g).a}
  rcases A.eq_empty_or_nonempty with hA | ⟨ρ,hρ,hg⟩
  · refine ⟨∅,finite_empty,by simp,?_⟩
    change CoversInoueActions ∅ A
    simp [hA,CoversInoueActions]
  let τ := (rebase (-1) 0).comp ρ
  refine ⟨{ρ,τ}, (finite_singleton _).insert _, (ncard_insert_le _ _).trans
    (by simp), ?_, ?_⟩
  · rintro σ (rfl | hσ)
    · exact ⟨hρ.hasExpansion,hρ.hasTranslation⟩
    obtain rfl := mem_singleton_iff.mp hσ
    exact ⟨hρ.hasExpansion.rebase _ _,hρ.hasTranslation.rebase (neg_ne_zero.mpr one_ne_zero) 0⟩
  · rintro σ ⟨hσ,hg'⟩
    obtain ⟨u,v,hu,rfl⟩ := hρ.rebase_of_common_expansion hσ.hasTranslation ⟨g,hg,hg'⟩
    rcases hu.lt_or_gt with hu | hu
    · refine ⟨τ,by simp, -u,v,neg_pos.mpr hu,MonoidHom.ext fun x ↦ ?_⟩
      change rebase u v (ρ x) = rebase (-u) v (rebase (-1) 0 (ρ x))
      rw [rebase_comp]; simp
    · exact ⟨ρ,mem_insert _ _,u,v,hu,rfl⟩

/-- At most four actions on the upper half-plane suffice for all markings.
No choice of a particular surface or presentation occurs in the conclusion. -/
theorem exists_four_inoue_actions (G : Type*) [Group G] :
    ∃ S : Set (G →* RealUpperAffine), S.Finite ∧ S.ncard ≤ 4 ∧
      CoversInoueActions S {σ | IsInoueAction σ} := by
  by_cases h : ∃ ρ : G →* RealUpperAffine, IsInoueAction ρ
  · obtain ⟨ρ,hρ⟩ := h
    obtain ⟨g,hg⟩ := hρ.hasExpansion
    obtain ⟨S,hS,hs,hs',hpos⟩ := exists_two_actions g
    obtain ⟨T,hT,ht,ht',hneg⟩ := exists_two_actions g⁻¹
    refine ⟨S ∪ T, hS.union hT, (ncard_union_le _ _).trans (Nat.add_le_add hs ht), ?_, ?_⟩
    · exact fun σ hσ ↦ hσ.elim (hs' σ) (ht' σ)
    intro σ hσ
    change IsInoueAction σ at hσ
    rcases (hρ.slope_ne_one hσ.hasExpansion hg).lt_or_gt with hn | hp
    · obtain ⟨τ,he,hf⟩ := hneg σ ⟨hσ,by
        rw [map_inv,inv_a]
        exact (one_lt_inv₀ (σ g).pos).mpr hn⟩
      exact ⟨τ,.inr he,hf⟩
    obtain ⟨τ,he,hf⟩ := hpos σ ⟨hσ,hp⟩
    exact ⟨τ,.inl he,hf⟩
  push Not at h
  exact ⟨∅,finite_empty,by simp, by simp [CoversInoueActions,h]⟩

end ComplexGeometry
