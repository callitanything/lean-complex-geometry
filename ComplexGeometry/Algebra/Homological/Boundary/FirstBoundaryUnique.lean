module

public import ComplexGeometry.Algebra.Homological.Boundary.FirstBoundaryIso

/-!
# Uniqueness and independence of the first derived comparison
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

def firstNatIso : F.rightDerived 1 ⋙ K ≅ H ⋙ G.rightDerived 1 :=
  NatIso.ofComponents (firstIso e hi) (fun f ↦ firstIso_naturality e hi f)

/-- To test a proposed comparison, it suffices to evaluate it on the
boundary of a single injective embedding. -/
theorem eq_firstIso_hom_iff (X : C)
    (f : K.obj ((F.rightDerived 1).obj X) ⟶ (G.rightDerived 1).obj (H.obj X)) :
    f = (firstIso e hi X).hom ↔
      K.map (rightDerivedBoundary (shortExact_injectiveSequence X) F) ≫ f =
        e.hom.app (injectiveSequence X).X₃ ≫
          rightDerivedBoundary (map_shortExact (shortExact_injectiveSequence X) H) G := by
  have := epi_map_injectiveBoundary F K X
  constructor
  · rintro rfl
    exact boundary_firstIso e hi (shortExact_injectiveSequence X)
  · intro h
    apply (cancel_epi (K.map (rightDerivedBoundary (shortExact_injectiveSequence X) F))).mp
    exact h.trans (boundary_firstIso e hi (shortExact_injectiveSequence X)).symm

theorem unique_firstIso {S : ShortComplex C} (h : S.ShortExact)
    [Injective S.X₂] [Injective (H.obj S.X₂)] :
    sequenceIso e h = firstIso e hi S.X₁ := by
  have := K.preservesFiniteColimits_of_preservesHomology
  have := epi_rightDerivedBoundary_of_isZero h F (F.isZero_rightDerived_obj_injective_succ 0 _)
  apply CategoryTheory.Iso.ext
  apply (cancel_epi (K.map (rightDerivedBoundary h F))).mp
  exact (sequenceIso_hom e h).trans (boundary_firstIso e hi h).symm

end RightBoundary

end ComplexGeometry
