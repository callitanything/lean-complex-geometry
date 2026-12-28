module

public import ComplexGeometry.Algebra.Homological.Resolution.ExactQuotientIso
public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveSequence

/-!
# Transporting the first derived object through an exact square
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u' w t w' t'

namespace RightBoundary

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {A : Type t} [Category.{w} A] [Abelian A] [EnoughInjectives A]
  {B : Type t'} [Category.{w'} B] [Abelian B]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
  {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
  {H : C ⥤ A} [H.Additive] [H.PreservesHomology]
  {K : D ⥤ B} [K.Additive] [K.PreservesHomology]
  (e : F ⋙ K ≅ H ⋙ G)
  {S : ShortComplex C} (h : S.ShortExact)

include h in
omit [EnoughInjectives C] [EnoughInjectives A] in
theorem map_shortExact (H : C ⥤ A) [H.Additive] [H.PreservesHomology] :
    (S.map H).ShortExact := by
  have := H.preservesFiniteLimits_of_preservesHomology
  have := H.preservesFiniteColimits_of_preservesHomology
  have := h.mono_f
  have := h.epi_g
  exact h.map H

variable [Injective S.X₂] [Injective (H.obj S.X₂)]

/-- A comparison for a single short exact sequence with injective middle
term, still injective after applying the exact functor on the source. -/
theorem exists_sequenceIso :
    ∃ φ : K.obj ((F.rightDerived 1).obj S.X₁) ≅ (G.rightDerived 1).obj (H.obj S.X₁),
      K.map (rightDerivedBoundary h F) ≫ φ.hom =
        e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G := by
  have := K.preservesFiniteColimits_of_preservesHomology
  have := epi_rightDerivedBoundary_of_isZero h F (F.isZero_rightDerived_obj_injective_succ 0 S.X₂)
  let T := ShortComplex.mk _ _ (map_comp_rightDerivedBoundary h F)
  have : Epi T.g := inferInstanceAs (Epi (rightDerivedBoundary h F))
  have : Epi (T.map K).g := inferInstanceAs (Epi (K.map T.g))
  let h' := map_shortExact h H
  have hi := epi_rightDerivedBoundary_of_isZero h' G
    (G.isZero_rightDerived_obj_injective_succ 0 (H.obj S.X₂))
  let T' := ShortComplex.mk _ _ (map_comp_rightDerivedBoundary h' G)
  have : Epi T'.g := hi
  refine ⟨quotientIso (S := T.map K) (T := T') ((map_exact_rightDerivedBoundary h F).map K)
    (map_exact_rightDerivedBoundary h' G) (e.app S.X₂) (e.app S.X₃) (e.hom.naturality S.g).symm,?_⟩
  exact quotientIso_hom (S := T.map K) (T := T') _ _ _ _ _

def sequenceIso :
    K.obj ((F.rightDerived 1).obj S.X₁) ≅ (G.rightDerived 1).obj (H.obj S.X₁) :=
  (exists_sequenceIso e h).choose

theorem sequenceIso_hom :
    K.map (rightDerivedBoundary h F) ≫ (sequenceIso e h).hom =
      e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G :=
  (exists_sequenceIso e h).choose_spec

end RightBoundary

end ComplexGeometry
