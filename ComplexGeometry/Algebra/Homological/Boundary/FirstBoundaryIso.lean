module

import ComplexGeometry.Algebra.Homological.Boundary.BoundaryTransport
public import ComplexGeometry.Algebra.Homological.Boundary.BoundarySequenceIso
public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveSequence

/-!
# First derived comparison determined by its action on boundaries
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
  (hi : ∀ X : C, Injective (H.obj (Injective.under X)))

/-- First derived comparison for an exact square preserving the chosen
injective embeddings on the source side. -/
def firstIso (X : C) :
    K.obj ((F.rightDerived 1).obj X) ≅ (G.rightDerived 1).obj (H.obj X) := by
  have := injective_injectiveSequence X
  have : Injective (H.obj (injectiveSequence X).X₂) := hi X
  exact sequenceIso e (shortExact_injectiveSequence X)

theorem boundary_firstIso_map {S : ShortComplex C} (h : S.ShortExact) {X : C}
    (a : S.X₁ ⟶ X) :
    K.map (rightDerivedBoundary h F) ≫ K.map ((F.rightDerived 1).map a) ≫
        (firstIso e hi X).hom =
      e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G ≫
        (G.rightDerived 1).map (H.map a) := by
  have := injective_injectiveSequence X
  have : Injective (H.obj (injectiveSequence X).X₂) := hi X
  exact sequenceIso_boundary e h (shortExact_injectiveSequence X) a

theorem boundary_firstIso {S : ShortComplex C} (h : S.ShortExact) :
    K.map (rightDerivedBoundary h F) ≫ (firstIso e hi S.X₁).hom =
      e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G := by
  have hw := boundary_firstIso_map e hi h (𝟙 _)
  erw [(F.rightDerived 1).map_id,K.map_id,Category.id_comp,H.map_id,
    (G.rightDerived 1).map_id,Category.comp_id] at hw
  exact hw

theorem epi_map_injectiveBoundary (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (K : D ⥤ B) [K.Additive] [K.PreservesHomology] (X : C) :
    Epi (K.map (rightDerivedBoundary (shortExact_injectiveSequence X) F)) := by
  have := K.preservesFiniteColimits_of_preservesHomology
  have := injective_injectiveSequence X
  have := epi_rightDerivedBoundary_of_isZero (shortExact_injectiveSequence X) F
    (F.isZero_rightDerived_obj_injective_succ 0 _)
  infer_instance

theorem firstIso_naturality {X Y : C} (a : X ⟶ Y) :
    K.map ((F.rightDerived 1).map a) ≫ (firstIso e hi Y).hom =
      (firstIso e hi X).hom ≫ (G.rightDerived 1).map (H.map a) := by
  have := epi_map_injectiveBoundary F K X
  apply (cancel_epi (K.map (rightDerivedBoundary (shortExact_injectiveSequence X) F))).mp
  refine (boundary_firstIso_map e hi (shortExact_injectiveSequence X) a).trans ?_
  erw [← Category.assoc (K.map _)]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (G.rightDerived 1).map (H.map a))
      (boundary_firstIso e hi (shortExact_injectiveSequence X)).symm)

end RightBoundary

end ComplexGeometry
