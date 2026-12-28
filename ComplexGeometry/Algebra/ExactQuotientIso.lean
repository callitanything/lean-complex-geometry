module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Transporting a cokernel presentation through a square of isomorphisms
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u

namespace RightBoundary

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T : ShortComplex C} (h : S.Exact) (k : T.Exact)
  (a : S.X₁ ≅ T.X₁) (b : S.X₂ ≅ T.X₂)
  (w : a.hom ≫ T.f = S.f ≫ b.hom)

include a w in
theorem comp_zero_of_square : S.f ≫ b.hom ≫ T.g = 0 := by
  rw [← Category.assoc,← w,Category.assoc,T.zero,comp_zero]

include w in
theorem inv_square : a.inv ≫ S.f = T.f ≫ b.inv := by
  rw [← cancel_mono b.hom,Category.assoc,Category.assoc,← w,CategoryTheory.Iso.inv_hom_id_assoc,
    CategoryTheory.Iso.inv_hom_id,Category.comp_id]

variable [Epi S.g] [Epi T.g]

/-- Isomorphism of the last terms of two exact rows, given a square of
isomorphisms on their presentations. -/
def quotientIso : S.X₃ ≅ T.X₃ where
  hom := h.desc _ (comp_zero_of_square a b w)
  inv := k.desc _ (comp_zero_of_square a.symm b.symm (inv_square a b w))
  hom_inv_id := by
    rw [← cancel_epi S.g,← Category.assoc,h.g_desc,Category.assoc,k.g_desc,
      CategoryTheory.Iso.symm_hom,CategoryTheory.Iso.hom_inv_id_assoc,Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi T.g,← Category.assoc,k.g_desc,Category.assoc,h.g_desc,
      CategoryTheory.Iso.symm_hom,CategoryTheory.Iso.inv_hom_id_assoc,Category.comp_id]

theorem quotientIso_hom :
    S.g ≫ (quotientIso h k a b w).hom = b.hom ≫ T.g :=
  h.g_desc _ _

end RightBoundary

end ComplexGeometry
