module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineChange
import ComplexGeometry.Manifold.Function.RealMaximum
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineCharacter

/-!
# Holomorphic sections with prescribed real affine monodromy
-/

@[expose] public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.RealUpperAffine

variable {X G : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]

/-- Holomorphic affine sections are represented by equivariant functions. -/
structure IsSection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (ρ : G →* RealUpperAffine) (f : X → ℂ) : Prop where
  holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f
  equivariant : ∀ g : G, ∀ x, f (g • x) = (ρ g).act (f x)

structure IsUpperSection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (ρ : G →* RealUpperAffine) (f : X → ℂ) : Prop extends IsSection E ρ f where
  pos : ∀ x, 0 < (f x).im

variable {ρ : G →* RealUpperAffine} {f g : X → ℂ}

theorem IsSection.sub (hf : IsSection E ρ f) (hg : IsSection E ρ g) (a : G) (x : X) :
    (f - g) (a • x) = (ρ a).a * (f - g) x := by
  rw [Pi.sub_apply, hf.equivariant, hg.equivariant, act, act, Pi.sub_apply,
    add_sub_add_right_eq_sub, mul_sub]

theorem IsSection.nonconstant (hf : IsSection E ρ f)
    (ht : HasTranslation ρ) (x : X) : ∃ y : X, f y ≠ f x := by
  obtain ⟨a,ha,hb⟩ := ht
  refine ⟨a • x, ?_⟩
  rw [hf.equivariant, act, ha, Complex.ofReal_one, one_mul]
  exact fun h ↦ hb (Complex.ofReal_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm)))

theorem IsSection.upper_of_nonneg [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
    (hf : IsSection E ρ f) (ht : HasTranslation ρ) (hi : ∀ x, 0 ≤ (f x).im) :
    IsUpperSection E ρ f := by
  refine ⟨hf,fun x ↦ ?_⟩
  by_contra! hx
  obtain ⟨y,hy⟩ := hf.nonconstant ht x
  exact hy (eq_of_im_part_min (hf.holomorphic.mdifferentiable (by simp)) x
    (fun z ↦ hx.trans (hi z)) y).symm

theorem IsSection.rebase (hf : IsSection E ρ f) (u v : ℝ) :
    IsSection E ((RealUpperAffine.rebase u v).comp ρ) (fun x ↦ u * f x + v) := by
  have hl : ContDiff ℂ ∞ (fun z : ℂ ↦ u * z + v) := by fun_prop
  refine ⟨hl.contMDiff.comp hf.holomorphic, fun g x ↦ ?_⟩
  rw [hf.equivariant, MonoidHom.comp_apply, rebase_act]

theorem IsUpperSection.rebase (hf : IsUpperSection E ρ f) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    IsUpperSection E ((RealUpperAffine.rebase u v).comp ρ) (fun x ↦ u * f x + v) := by
  refine ⟨hf.toIsSection.rebase u v,fun x ↦ ?_⟩
  simpa using mul_pos hu (hf.pos x)

end ComplexGeometry.RealUpperAffine
