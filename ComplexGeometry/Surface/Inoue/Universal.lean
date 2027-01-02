module

import ComplexGeometry.Topology.Covering.Quotient.QuotientMarking
import ComplexGeometry.Surface.Inoue.Period.UpperSection
public import ComplexGeometry.Surface.Inoue.Group.Marking
import ComplexGeometry.Manifold.Covering.UniversalComparison
public import ComplexGeometry.Manifold.UpperHalfPlane.AffineSection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Surface.Inoue.Period.Weight

/-!
# The real affine action on any universal cover of an Inoue surface

All choices of marking use the same abstract group G.
The source of the universal covering can have its own charted structure.
-/

@[expose] public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem IsInoueGroup.exists_compact_quotient {H : Subgroup UpperAffine} (h : IsInoueGroup H) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (q : InouePlane → Y),
      IsQuotientCoveringMap q H := by
  cases h with
  | translation d => exact ⟨d.data.Surface,inferInstance,inferInstance,d.data.proj,d.quotient⟩
  | shear d => exact ⟨d.Surface,inferInstance,inferInstance,d.proj,d.quotient⟩

/-- A simply connected presentation, with its deck action, transported
to the fixed space T. -/
def IsInoueUniversalCover (E T G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace T] [ChartedSpace E T] [Group G] [MulAction G T] : Prop :=
  ∃ H : Subgroup UpperAffine, IsInoueGroup H ∧
    ∃ (i : G ≃* H) (e : T ≃ₘ⟮𝓘(ℂ,E), 𝓘(ℂ,ℂ × ℂ)⟯ InouePlane),
      ∀ g : G, ∀ x, e (g • x) = i g • e x

variable {E T G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace T] [ChartedSpace E T] [Group G] [MulAction G T]

theorem IsInoueSurface.universalCover {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] (h : IsInoueSurface F X)
    [SimplyConnectedSpace T] {p : T → X} (hp : IsQuotientCoveringMap p G)
    (hd : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) : IsInoueUniversalCover E T G := by
  let := ChartedSpace.locallyPathConnectedSpace E T
  let := ChartedSpace.locallyPathConnectedSpace (ℂ × ℂ) InouePlane
  obtain ⟨_,H,q,hH,hq,hq'⟩ := h
  obtain ⟨x,hx⟩ := hp.surjective (q InouePlane.base)
  obtain ⟨e,⟨_,he⟩,_⟩ :=
    existsUnique_universal_diffeomorph hp.isCoveringMap hq.isCoveringMap hd hq' hx
  obtain ⟨i,hi⟩ := exists_action_equiv_of_conjugacy hp hq (Homeomorph.refl _) e.toHomeomorph he
  exact ⟨H,hH,i,e,hi⟩

namespace IsInoueUniversalCover

open RealUpperAffine

private theorem symm_smul {H : Subgroup UpperAffine} {i : G ≃* H}
    {e : T ≃ₘ⟮𝓘(ℂ,E), 𝓘(ℂ,ℂ × ℂ)⟯ InouePlane}
    (h : ∀ g : G, ∀ x, e (g • x) = i g • e x) (a : H) (y : InouePlane) :
    e.symm (a • y) = i.symm a • e.symm y := by
  apply e.injective
  change e (e.symm (a • y)) = e (i.symm a • e.symm y)
  rw [h, i.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]

variable (h : IsInoueUniversalCover E T G)
include h

theorem eq_zero_of_slope {ρ : G →* RealUpperAffine} (hn : HasExpansion ρ)
    {f : T → ℂ} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
    (he : ∀ a : G, ∀ x, f (a • x) = (ρ a).a * f x) (x : T) : f x = 0 := by
  obtain ⟨H,hH,i,e,hg⟩ := h
  obtain ⟨X,_,_,p,hp⟩ := hH.exists_compact_quotient
  obtain ⟨g,hg'⟩ := hn.nontrivial
  have hne : ∃ a, ((ρ.comp i.symm.toMonoidHom) a).a ≠ 1 :=
    ⟨i g,by simpa using hg'⟩
  have hl (a : H) (y : InouePlane) :
      (f ∘ e.symm) (a • y) = ((ρ.comp i.symm.toMonoidHom) a).a * (f ∘ e.symm) y := by
    exact (congrArg f (symm_smul hg a y)).trans (he _ _)
  simpa using InouePlane.eq_zero_of_slope hH hp (hf.comp e.symm.contMDiff) hl hne (e x)

theorem eq_of_sections {ρ : G →* RealUpperAffine} (hn : HasExpansion ρ)
    {f g : T → ℂ} (hf : IsSection E ρ f) (hg : IsSection E ρ g) : f = g := by
  funext x
  apply sub_eq_zero.mp
  exact h.eq_zero_of_slope hn (f := f - g) (hf.holomorphic.sub hg.holomorphic) (hf.sub hg) x

/-- A choice of horizontal coordinate against which all other
upper sections can be compared on this same cover. -/
theorem exists_common_coordinate :
    ∃ (ρ : G →* RealUpperAffine) (f : T → ℂ), IsInoueAction ρ ∧ IsUpperSection E ρ f ∧
      IsOpenMap f ∧ ∀ {σ : G →* RealUpperAffine} {g : T → ℂ}, HasTranslation σ →
        IsUpperSection E σ g → ∃ u v : ℝ, 0 < u ∧ (∀ x, g x = u * f x + v) ∧
          σ = (rebase u v).comp ρ := by
  obtain ⟨H,hH,i,e,he⟩ := h
  let ρ := (UpperAffine.projection H).comp i.toMonoidHom
  have hu := InouePlane.horizontal_section H
  refine ⟨ρ, fun x ↦ (e x).val.1, ⟨H,hH,i,rfl⟩, ⟨⟨hu.holomorphic.comp e.contMDiff,
    fun a x ↦ ?_⟩, fun x ↦ hu.pos (e x)⟩,
    isOpenMap_fst.comp (inoueDomain.isOpen.isOpenMap_subtypeVal.comp e.toHomeomorph.isOpenMap),
    fun {σ} {g} ht hg ↦ ?_⟩
  · rw [he]; rfl
  have ht' : HasTranslation (σ.comp i.symm.toMonoidHom) := by
    obtain ⟨a,ha,hb⟩ := ht
    exact ⟨i a,by simp [ha,hb]⟩
  have hg' : IsUpperSection (ℂ × ℂ) (σ.comp i.symm.toMonoidHom) (g ∘ e.symm) := by
    refine ⟨⟨hg.holomorphic.comp e.symm.contMDiff, fun a x ↦ ?_⟩,fun x ↦ hg.pos _⟩
    exact (congrArg g (symm_smul he a x)).trans (hg.equivariant _ _)
  obtain ⟨u,v,hp,hg₁,hg₂⟩ := InouePlane.form_of_upperSection hH ht' hg'
  exact ⟨u,v,hp,fun x ↦ by simpa using hg₁ (e x),
    MonoidHom.ext fun a ↦ by simpa [ρ] using DFunLike.congr_fun hg₂ (i a)⟩

theorem exists_upperSection :
    ∃ (ρ : G →* RealUpperAffine) (f : T → ℂ), IsInoueAction ρ ∧ IsUpperSection E ρ f := by
  obtain ⟨ρ,f,hr,hf,_⟩ := h.exists_common_coordinate
  exact ⟨ρ,f,hr,hf⟩

theorem isOpenMap_upperSection {ρ : G →* RealUpperAffine} {f : T → ℂ}
    (hr : HasTranslation ρ) (hf : IsUpperSection E ρ f) : IsOpenMap f := by
  obtain ⟨τ,w,_,_,ho,hw⟩ := h.exists_common_coordinate
  obtain ⟨u,v,hu,he,_⟩ := hw hr hf
  rw [funext he]
  exact (Homeomorph.addRight (v : ℂ)).isOpenMap.comp
    ((Homeomorph.mulLeft₀ (u : ℂ) (Complex.ofReal_ne_zero.mpr hu.ne')).isOpenMap.comp ho)

theorem conjugate_of_upperSections {ρ σ : G →* RealUpperAffine} {f g : T → ℂ}
    (hr : HasTranslation ρ) (hs : HasTranslation σ)
    (hf : IsUpperSection E ρ f) (hg : IsUpperSection E σ g) :
    PositivelyConjugate ρ σ := by
  obtain ⟨τ,w,_,_,_,hw⟩ := h.exists_common_coordinate
  obtain ⟨a,b,ha,_,hf'⟩ := hw hr hf
  obtain ⟨u,v,hu,_,hg'⟩ := hw hs hg
  have h₁ : PositivelyConjugate τ ρ := ⟨a,b,ha,hf'⟩
  exact h₁.symm.trans ⟨u,v,hu,hg'⟩

theorem transition {ρ σ : G →* RealUpperAffine} {f g : T → ℂ}
    (hr : HasTranslation ρ) (hs : HasTranslation σ)
    (hf : IsUpperSection E ρ f) (hg : IsUpperSection E σ g) :
    ∃ A : RealUpperAffine, ∀ x, g x = A.act (f x) := by
  obtain ⟨τ,w,_,_,_,hw⟩ := h.exists_common_coordinate
  obtain ⟨a,b,ha,hf',_⟩ := hw hr hf
  obtain ⟨u,v,hu,hg',_⟩ := hw hs hg
  let A : RealUpperAffine := ⟨a,b,ha⟩
  let B : RealUpperAffine := ⟨u,v,hu⟩
  refine ⟨B * A⁻¹,fun x ↦ ?_⟩
  rw [hf',hg']
  change B.act (w x) = (B * A⁻¹).act (A.act (w x))
  rw [← act_mul, inv_mul_cancel_right]

end IsInoueUniversalCover

end ComplexGeometry
