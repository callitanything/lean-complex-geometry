module

public import ComplexGeometry.Algebra.Homological.Boundary.BoundarySequenceIso
import ComplexGeometry.Algebra.Homological.Boundary.BoundaryNaturality
import ComplexGeometry.Algebra.Homological.Resolution.InjectiveSequence

/-!
# Characterizing the comparison on arbitrary short exact sequences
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
  {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact)
  [Injective T.X₂] [Injective (H.obj T.X₂)]

/-- Characterization of the comparison on every short exact sequence
mapping to the chosen presentation. -/
theorem sequenceIso_boundary (a : S.X₁ ⟶ T.X₁) :
    K.map (rightDerivedBoundary h F) ≫ K.map ((F.rightDerived 1).map a) ≫
        (sequenceIso e k).hom =
      e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G ≫
        (G.rightDerived 1).map (H.map a) := by
  obtain ⟨φ,rfl⟩ := exists_rowMap_of_injective (T := T) h a
  have he : K.map (F.map φ.τ₃) ≫ e.hom.app T.X₃ =
      e.hom.app S.X₃ ≫ G.map (H.map φ.τ₃) := e.hom.naturality φ.τ₃
  have ht : rightDerivedBoundary (map_shortExact h H) G ≫
        (G.rightDerived 1).map (H.map φ.τ₁) =
      G.map (H.map φ.τ₃) ≫ rightDerivedBoundary (map_shortExact k H) G :=
    rightDerivedBoundary_naturality (map_shortExact h H) (map_shortExact k H)
      (H.mapShortComplex.map φ) G
  rw [← Category.assoc,← K.map_comp,rightDerivedBoundary_naturality h k φ,K.map_comp,
    Category.assoc,sequenceIso_hom,← Category.assoc,he,Category.assoc,ht]

end RightBoundary

end ComplexGeometry
