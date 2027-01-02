module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.BoundaryLiftTransfer
public import ComplexGeometry.Algebra.Homological.Boundary.FirstBoundaryIso
public import Oka.LocalImage
public import Mathlib.Combinatorics.Matroid.Init
public import ComplexGeometry.Sheaf.Cohomology.Connecting.BoundaryLift

/-!
# A simultaneous lift comparison for an injective middle term
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u' w t

open TopologicalSpace Oka.Transfer Oka.Grauert

namespace RightBoundary

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {A : Type t} [Category.{w} A] [Abelian A] [EnoughInjectives A]
  {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
  {G : A ⥤ SheafOfModules.{0} R} [G.Additive] [PreservesFiniteLimits G]
  {H : C ⥤ A} [H.Additive] [H.PreservesHomology]
  {K : D ⥤ SheafOfModules.{0} R} [K.Additive] [K.PreservesHomology]
  (e : F ⋙ K ≅ H ⋙ G)
  (hi : ∀ X : C, Injective (H.obj (Injective.under X)))
  {S : ShortComplex A} {T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact)
  (a : H.obj T.X₁ ≅ S.X₁)

/-- An injective middle term supplies a simultaneous comparison for all opens. -/
theorem exists_maps_lift_sub [Injective (H.obj T.X₂)] :
    ∃ (u : S.X₂ ⟶ H.obj T.X₂) (v : S.X₃ ⟶ H.obj T.X₃),
      S.f ≫ u = a.inv ≫ H.map T.f ∧ S.g ≫ v = u ≫ H.map T.g ∧
      ∀ (U : Opens Y) (s : Sec (G.obj S.X₃) U) (r : Sec (K.obj (F.obj T.X₃)) U),
        action (rightDerivedBoundary h G) U s =
          action (K.map (rightDerivedBoundary k F) ≫
            (firstIso e hi T.X₁ ≪≫ (G.rightDerived 1).mapIso a).hom) U r →
        lifts (G.map (H.map T.g)) (action (G.map v) U s -
          (show Sec (G.obj (H.obj T.X₃)) U from action (e.hom.app T.X₃) U r)) := by
  have : Injective (T.map H).X₂ := inferInstanceAs (Injective (H.obj T.X₂))
  obtain ⟨φ,hw⟩ := exists_rowMap_of_injective (T := T.map H) h a.inv
  refine ⟨φ.τ₂,φ.τ₃,?_,φ.comm₂₃.symm,fun U s r ↦
    lift_sub_of_transfer e hi h k φ a hw s r⟩
  rw [← hw]
  exact φ.comm₁₂.symm

end RightBoundary

end ComplexGeometry
