module

public import Mathlib.Algebra.Module.SnakeLemma

/-!
# Quotients by compatible endomorphisms of an exact row
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  {a : A →ₗ[k] A} {b : B →ₗ[k] B} {c : C →ₗ[k] C}
  {i : A →ₗ[k] B} {p : B →ₗ[k] C}
  (hi : i.comp a = b.comp i) (hp : p.comp b = c.comp p)

/-- The map of cokernels induced by a commuting square. -/
def quotientMapOfSquare : (A ⧸ a.range) →ₗ[k] (B ⧸ b.range) :=
  a.range.mapQ b.range i (by
    rintro _ ⟨x,rfl⟩
    exact ⟨i x, (LinearMap.congr_fun hi x).symm⟩)

theorem quotientMapOfSquare_mk (x : A) :
    quotientMapOfSquare hi (a.range.mkQ x) = b.range.mkQ (i x) := rfl

theorem surjective_quotientMapOfSquare (hs : Surjective i) :
    Surjective (quotientMapOfSquare hi) := by
  intro z
  obtain ⟨y,rfl⟩ := b.range.mkQ_surjective z
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨_, quotientMapOfSquare_mk hi x⟩

theorem exact_quotientMapOfSquare (he : Exact i p) (hs : Surjective p) :
    Exact (quotientMapOfSquare hi) (quotientMapOfSquare hp) := by
  intro z
  obtain ⟨y,rfl⟩ := b.range.mkQ_surjective z
  rw [quotientMapOfSquare_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := hs w
    have hz : p (y - b v) = 0 := by
      rw [map_sub, show p (b v) = c (p v) from LinearMap.congr_fun hp v,hw,sub_self]
    obtain ⟨x,hx⟩ := (he _).mp hz
    refine ⟨a.range.mkQ x,?_⟩
    rw [quotientMapOfSquare_mk,hx,map_sub]
    rw [show b.range.mkQ (b v) = 0 from (LinearMap.exact_map_mkQ_range b _).mpr ⟨v,rfl⟩,sub_zero]
  · rintro ⟨w,hw⟩
    obtain ⟨x,rfl⟩ := a.range.mkQ_surjective w
    apply (LinearMap.exact_map_mkQ_range c _).mp
    rw [← quotientMapOfSquare_mk hp, ← hw, quotientMapOfSquare_mk, quotientMapOfSquare_mk,
      (he _).mpr ⟨x,rfl⟩,map_zero]

end ComplexGeometry
