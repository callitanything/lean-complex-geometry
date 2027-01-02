module

import ComplexGeometry.Surface.Inoue.Period.Weight
public import ComplexGeometry.Manifold.UpperHalfPlane.AffineSection
import ComplexGeometry.Surface.Inoue.Upper.Horizontal
import Mathlib.Geometry.Manifold.Algebra.Monoid
public import ComplexGeometry.Surface.Inoue.Basic
import ComplexGeometry.Surface.Inoue.Action.Diagonal

/-!
# Affine sections over the Inoue plane

For a prescribed affine action, a holomorphic solution of the
gluing equations is unique when its slope character is nontrivial.
An upper solution identifies the representation with a positive
real affine conjugate of the horizontal action.
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

namespace InouePlane

open RealUpperAffine

variable {H : Subgroup UpperAffine} {ρ : H →* RealUpperAffine} {f g : InouePlane → ℂ}

theorem horizontal_section (H : Subgroup UpperAffine) :
    IsUpperSection (ℂ × ℂ) (UpperAffine.projection H) (fun x : InouePlane ↦ x.val.1) :=
  ⟨⟨contDiff_fst.contMDiff.comp contMDiff_subtypeVal, fun _ _ ↦ rfl⟩, height_pos⟩

theorem eq_of_sections {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {p : InouePlane → X} (h : IsInoueGroup H) (hp : IsQuotientCoveringMap p H)
    (hn : ∃ a, (ρ a).a ≠ 1) (hf : IsSection (ℂ × ℂ) ρ f) (hg : IsSection (ℂ × ℂ) ρ g) :
    f = g := by
  funext x
  apply sub_eq_zero.mp
  exact eq_zero_of_slope h hp (u := f - g)
    (hf.holomorphic.sub hg.holomorphic) (hf.sub hg) hn x

theorem form_of_upperSection (h : IsInoueGroup H)
    (ht : HasTranslation ρ) (hf : IsUpperSection (ℂ × ℂ) ρ f) :
    ∃ u v : ℝ, 0 < u ∧ (∀ x : InouePlane, f x = u * x.val.1 + v) ∧
      ρ = (rebase u v).comp (UpperAffine.projection H) := by
  rcases h.expanding.horizontal_cases hf.holomorphic hf.pos
      (fun g ↦ ⟨_,_,(ρ g).pos,hf.equivariant g⟩) with hconst | ⟨u,v,hu,he⟩
  · obtain ⟨y,hy⟩ := hf.toIsSection.nonconstant ht base
    exact (hy (hconst y)).elim
  refine ⟨u,v,hu,he,?_⟩
  apply MonoidHom.ext
  intro a
  apply ext_of_act_eq (hf.pos base)
  rw [← hf.equivariant, he, he, MonoidHom.comp_apply, rebase_act]
  rfl

theorem exists_upperSection_iff (h : IsInoueGroup H) (ht : HasTranslation ρ) :
    (∃ f : InouePlane → ℂ, IsUpperSection (ℂ × ℂ) ρ f) ↔
      ∃ u v : ℝ, 0 < u ∧ ρ = (rebase u v).comp (UpperAffine.projection H) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨u,v,hu,_,he⟩ := form_of_upperSection h ht hf
    exact ⟨u,v,hu,he⟩
  · rintro ⟨u,v,hu,rfl⟩
    exact ⟨_,(horizontal_section H).rebase hu v⟩

end InouePlane

end ComplexGeometry
