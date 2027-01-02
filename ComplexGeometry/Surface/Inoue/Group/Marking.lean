module

import ComplexGeometry.Surface.Inoue.Action.AffineAction
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineChange
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineCharacter
public import ComplexGeometry.Surface.Inoue.Basic
import ComplexGeometry.Surface.Inoue.Action.Diagonal
import ComplexGeometry.Surface.Inoue.Map.Orientation

/-!
# Markings of the real affine action of an Inoue group

An abstract group is fixed while the presentation of the surface
varies. A marking identifies it with the group in one presentation.
-/

@[expose] public section

open Function Set
open Real

namespace ComplexGeometry

variable {G : Type*} [Group G]

/-- The first-coordinate action transported by an abstract marking. -/
def IsInoueAction (ρ : G →* RealUpperAffine) : Prop :=
  ∃ H : Subgroup UpperAffine, IsInoueGroup H ∧ ∃ e : G ≃* H,
    ρ = (UpperAffine.projection H).comp e.toMonoidHom

namespace RealUpperAffine

def HasExpansion (ρ : G →* RealUpperAffine) : Prop := ∃ g, 1 < (ρ g).a

theorem HasExpansion.nontrivial {ρ : G →* RealUpperAffine} (h : HasExpansion ρ) :
    ∃ g, (ρ g).a ≠ 1 := h.imp (fun _ h ↦ h.ne')

theorem HasExpansion.rebase {ρ : G →* RealUpperAffine} (h : HasExpansion ρ) (u v : ℝ) :
    HasExpansion ((RealUpperAffine.rebase u v).comp ρ) := h

theorem HasTranslation.rebase {ρ : G →* RealUpperAffine} (h : HasTranslation ρ)
    {u : ℝ} (hu : u ≠ 0) (v : ℝ) : HasTranslation ((RealUpperAffine.rebase u v).comp ρ) := by
  obtain ⟨g,hg,hn⟩ := h
  exact ⟨g,hg,by simp only [MonoidHom.comp_apply, rebase_b, hg, sub_self, zero_mul, add_zero]
                 exact mul_ne_zero hu hn⟩

/-- Positive real affine changes preserve the upper half-plane. -/
def PositivelyConjugate (ρ σ : G →* RealUpperAffine) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ σ = (rebase u v).comp ρ

namespace PositivelyConjugate

variable {ρ σ τ : G →* RealUpperAffine}

@[refl] theorem refl (ρ : G →* RealUpperAffine) : PositivelyConjugate ρ ρ := by
  refine ⟨1,0,one_pos,?_⟩
  apply MonoidHom.ext
  intro g
  ext <;> simp

@[symm] theorem symm (h : PositivelyConjugate ρ σ) : PositivelyConjugate σ ρ := by
  obtain ⟨u,v,hu,rfl⟩ := h
  exact ⟨_,_,inv_pos.mpr hu,MonoidHom.ext fun g ↦ (rebase_inv hu.ne' v (ρ g)).symm⟩

theorem trans (h : PositivelyConjugate ρ σ) (h' : PositivelyConjugate σ τ) :
    PositivelyConjugate ρ τ := by
  obtain ⟨u,v,hu,rfl⟩ := h
  obtain ⟨a,b,ha,rfl⟩ := h'
  exact ⟨_,_,mul_pos ha hu,MonoidHom.ext fun g ↦ rebase_comp a b u v (ρ g)⟩

theorem precomp (h : PositivelyConjugate ρ σ) {K : Type*} [Group K] (p : K →* G) :
    PositivelyConjugate (ρ.comp p) (σ.comp p) := by
  obtain ⟨u,v,hu,rfl⟩ := h
  exact ⟨u,v,hu,rfl⟩

end PositivelyConjugate

end RealUpperAffine

namespace IsInoueAction

open RealUpperAffine

variable {ρ σ : G →* RealUpperAffine} (h : IsInoueAction ρ)
include h

theorem hasExpansion : HasExpansion ρ := by
  obtain ⟨H,hH,e,rfl⟩ := h
  obtain ⟨a,ha,hn,_⟩ := hH.expanding.scale
  obtain ⟨g,hg⟩ := e.surjective ⟨a,ha⟩
  exact ⟨g,by change 1 < (e g).val.a; rw [hg]; exact hn⟩

theorem hasTranslation : HasTranslation ρ := by
  obtain ⟨H,hH,e,rfl⟩ := h
  obtain ⟨a,ha,hn,hb,_⟩ := hH.expanding.period
  obtain ⟨g,hg⟩ := e.surjective ⟨a,ha⟩
  refine ⟨g,?_⟩
  change (e g).val.a = 1 ∧ (e g).val.b ≠ 0
  rw [hg]
  exact ⟨hn,hb⟩

theorem slope_ne_one (hs : HasExpansion σ) {g : G} (hg : 1 < (ρ g).a) :
    (σ g).a ≠ 1 := by
  obtain ⟨H,hH,e,rfl⟩ := h
  obtain ⟨c,hc⟩ := hH.logSlope_proportional (σ.comp e.symm.toMonoidHom)
  have hall (x : G) : log (σ x).a = c * log (e x).val.a := by
    simpa using hc (e x)
  obtain ⟨y,hy⟩ := hs
  have hn : c ≠ 0 := by
    intro hz
    have he := hall y
    rw [hz, zero_mul] at he
    exact (log_pos hy).ne' he
  intro he
  have he' := hall g
  rw [he,log_one] at he'
  exact mul_ne_zero hn (log_pos hg).ne' he'.symm

theorem rebase_of_common_expansion (ht : HasTranslation σ)
    (he : ∃ g, 1 < (ρ g).a ∧ 1 < (σ g).a) :
    ∃ u v : ℝ, u ≠ 0 ∧ σ = (rebase u v).comp ρ := by
  obtain ⟨H,hH,e,rfl⟩ := h
  have ht' : HasTranslation (σ.comp e.symm.toMonoidHom) := by
    obtain ⟨a,ha,hb⟩ := ht
    refine ⟨e a,?_⟩
    simp [ha,hb]
  obtain ⟨a,h₁,h₂⟩ := he
  obtain ⟨u,v,hu,hs⟩ := hH.rebase_of_common_expansion
    ⟨e a,h₁,by simpa using h₂⟩ ht'
  refine ⟨u,v,hu,MonoidHom.ext fun g ↦ ?_⟩
  simpa using DFunLike.congr_fun hs (e g)

end IsInoueAction

end ComplexGeometry
