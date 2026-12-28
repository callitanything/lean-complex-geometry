module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Realizing module homology inside the quotient by boundaries
-/

public section

open CategoryTheory Function

namespace ComplexGeometry

variable {R : Type*} [Ring R] {A : Type*} [AddCommGroup A]

/-- In any additive presentation of the middle module modulo boundaries,
the homology group embeds as the classes represented by cycles. -/
theorem exists_homology_embedding_with_cycles (S : ShortComplex (ModuleCat R))
    (π : S.X₂ →+ A) (he : ∀ x, π x = 0 ↔ ∃ y, S.f y = x) :
    ∃ e : S.homology →+ A, Injective e ∧ (∀ x, π x ∈ e.range ↔ S.g x = 0) ∧
      ∀ z : S.cycles, e (S.homologyπ z) = π (S.iCycles z) := by
  classical
  let C := LinearMap.ker S.g.hom
  let B := LinearMap.range S.moduleCatToCycles
  let q : C →+ A := π.comp C.subtype.toAddMonoidHom
  have hker (x : C) : q x = 0 ↔ x ∈ B := by
    change π x.val = 0 ↔ x ∈ LinearMap.range S.moduleCatToCycles
    rw [he]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  have hkill : B.toAddSubgroup ≤ q.ker := by
    intro x hx
    exact (hker x).mpr hx
  let e₀ : C ⧸ B →+ A := QuotientAddGroup.lift B.toAddSubgroup q hkill
  have he₀ (x : C) : e₀ (Submodule.Quotient.mk x) = π x.val := rfl
  have hinj : Injective e₀ := by
    apply (AddMonoidHom.ker_eq_bot_iff e₀).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    change e₀ (Submodule.Quotient.mk z) = 0 at hx
    change Submodule.Quotient.mk z = 0
    apply (QuotientAddGroup.eq_zero_iff z).mpr
    apply (hker z).mp
    change π z.val = 0
    simpa only [he₀] using hx
  let e : S.homology →+ A := e₀.comp S.moduleCatHomologyIso.hom.hom.toAddMonoidHom
  have hiso : Injective S.moduleCatHomologyIso.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine ⟨e, hinj.comp hiso, ?_, ?_⟩
  case refine_2 =>
    intro z
    change e₀ (S.moduleCatHomologyIso.hom (S.homologyπ z)) = _
    rw [S.π_moduleCatCyclesIso_hom_apply, he₀, S.moduleCatCyclesIso_hom_i_apply]
  intro x
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (S.moduleCatHomologyIso.hom v)
    have hv' : π z.val = π x := by
      change e₀ (S.moduleCatHomologyIso.hom v) = π x at hv
      rw [← hz] at hv
      change e₀ (Submodule.Quotient.mk z) = π x at hv
      exact (he₀ z).symm.trans hv
    have hboundary : ∃ y, S.f y = x - z.val := (he _).mp (by
      rw [map_sub, ← hv', sub_self])
    obtain ⟨y, hy⟩ := hboundary
    have hz0 : S.g z.val = 0 := z.property
    have hh := S.moduleCat_zero_apply y
    rw [hy, map_sub, hz0, sub_zero] at hh
    exact hh
  · intro hx
    let z : C := ⟨x, hx⟩
    let v : S.homology := S.moduleCatHomologyIso.inv (Submodule.Quotient.mk z)
    refine ⟨v, ?_⟩
    change e₀ (S.moduleCatHomologyIso.hom (S.moduleCatHomologyIso.inv _)) = π x
    rw [S.moduleCatHomologyIso.inv_hom_id_apply, he₀]

theorem exists_homology_embedding (S : ShortComplex (ModuleCat R))
    (π : S.X₂ →+ A) (he : ∀ x, π x = 0 ↔ ∃ y, S.f y = x) :
    ∃ e : S.homology →+ A, Injective e ∧ ∀ x, π x ∈ e.range ↔ S.g x = 0 := by
  obtain ⟨e, h, hr, _⟩ := exists_homology_embedding_with_cycles S π he
  exact ⟨e, h, hr⟩

end ComplexGeometry
