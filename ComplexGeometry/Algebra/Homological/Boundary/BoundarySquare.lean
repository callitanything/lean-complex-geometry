module

public import ComplexGeometry.Algebra.Homological.Boundary.FirstBoundaryIso
import ComplexGeometry.Algebra.Homological.Boundary.BoundaryNaturality

/-!
# Boundary compatibility for a map to a second presentation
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
  {S : ShortComplex C} {T : ShortComplex A} (h : S.ShortExact) (k : T.ShortExact)
  (φ : S.map H ⟶ T)

/-- The first component of the row map, with its source written as an image. -/
abbrev firstComponent : H.obj S.X₁ ⟶ T.X₁ := φ.τ₁

/-- The third component of the row map, with its source written as an image. -/
abbrev lastComponent : H.obj S.X₃ ⟶ T.X₃ := φ.τ₃

theorem boundary_row :
    K.map (rightDerivedBoundary h F) ≫ (firstIso e hi S.X₁).hom ≫
        (G.rightDerived 1).map (firstComponent φ) =
      e.hom.app S.X₃ ≫ G.map (lastComponent φ) ≫ rightDerivedBoundary k G := by
  rw [← Category.assoc,boundary_firstIso,Category.assoc]
  exact congrArg (e.hom.app S.X₃ ≫ ·)
    (rightDerivedBoundary_naturality (map_shortExact h H) k φ G)

theorem boundary_row_comp {X : C} {Y : A} (a : S.X₁ ⟶ X) (b : T.X₁ ⟶ Y)
    (i : H.obj X ≅ Y) (w : firstComponent φ ≫ b = H.map a ≫ i.hom) :
    K.map (rightDerivedBoundary h F ≫ (F.rightDerived 1).map a) ≫
        (firstIso e hi X ≪≫ (G.rightDerived 1).mapIso i).hom =
      e.hom.app S.X₃ ≫ G.map (lastComponent φ) ≫ rightDerivedBoundary k G ≫
        (G.rightDerived 1).map b := by
  simp only [CategoryTheory.Iso.trans_hom,CategoryTheory.Functor.mapIso_hom]
  rw [K.map_comp,Category.assoc,← Category.assoc _ (firstIso e hi X).hom,firstIso_naturality,
    Category.assoc,← (G.rightDerived 1).map_comp,← w,(G.rightDerived 1).map_comp]
  simpa only [Category.assoc] using congrArg (· ≫ (G.rightDerived 1).map b)
    (boundary_row e hi h k φ)

theorem boundary_iso_comp {X : C} {Y : A} (a : S.X₁ ⟶ X) (i : H.obj X ≅ Y) :
    K.map (rightDerivedBoundary h F ≫ (F.rightDerived 1).map a) ≫
        (firstIso e hi X ≪≫ (G.rightDerived 1).mapIso i).hom =
      e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G ≫
        (G.rightDerived 1).map (H.map a ≫ i.hom) := by
  simp only [CategoryTheory.Iso.trans_hom,CategoryTheory.Functor.mapIso_hom]
  rw [K.map_comp,(G.rightDerived 1).map_comp]
  simpa only [Category.assoc] using congrArg (· ≫ (G.rightDerived 1).map i.hom)
    (boundary_firstIso_map e hi h a)

end RightBoundary

end ComplexGeometry
