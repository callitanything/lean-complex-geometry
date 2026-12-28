module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotient

/-!
# A map of first quotients depends only on its left component
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {G : C ⥤ D} [G.Additive] {T R : ShortComplex C}

theorem FirstQuotient.comp_eq_of_left_eq
    (r : FirstQuotient G R) (hT : T.ShortExact) (u v : T ⟶ R) (e : u.τ₁ = v.τ₁) :
    G.map u.τ₃ ≫ r.π = G.map v.τ₃ ≫ r.π := by
  let : Epi T.g := hT.epi_g
  have hd : T.f ≫ (u.τ₂ - v.τ₂) = 0 := by
    rw [Preadditive.comp_sub, ← u.comm₁₂, ← v.comm₁₂, e, sub_self]
  let k := hT.exact.desc (u.τ₂ - v.τ₂) hd
  have hk : T.g ≫ k = u.τ₂ - v.τ₂ := hT.exact.g_desc _ _
  have hk3 : u.τ₃ - v.τ₃ = k ≫ R.g := by
    apply (cancel_epi T.g).mp
    rw [Preadditive.comp_sub, ← u.comm₂₃, ← v.comm₂₃, ← Preadditive.sub_comp,
      ← Category.assoc, hk]
  have hz : G.map (u.τ₃ - v.τ₃) ≫ r.π = 0 := by
    rw [hk3, G.map_comp, Category.assoc, r.zero, CategoryTheory.Limits.comp_zero]
  rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero] at hz
  exact hz

theorem FirstQuotient.map_eq_of_left_eq
    (q : FirstQuotient G T) (r : FirstQuotient G R)
    (hT : T.ShortExact) (u v : T ⟶ R) (e : u.τ₁ = v.τ₁) :
    q.map r u = q.map r v := by
  let : Epi q.π := q.epi
  apply (cancel_epi q.π).mp
  rw [q.π_map r u, q.π_map r v]
  exact r.comp_eq_of_left_eq hT u v e

end DirectImage

end ComplexGeometry
