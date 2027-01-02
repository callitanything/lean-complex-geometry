module

import ComplexGeometry.Sheaf.Cohomology.Connecting.BoundaryLift
public import ComplexGeometry.Algebra.Homological.Boundary.FirstBoundaryIso
public import Oka.LocalImage

/-!
# Transferring a representative to a second presentation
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
  (φ : S ⟶ T.map H) (a : H.obj T.X₁ ≅ S.X₁)
  {U : Opens Y} {x : Y}

/-- Lift the difference between a local representative and the transfer
of an ambient one after comparing their boundaries. -/
theorem lift_sub_of_transfer (w : φ.τ₁ = a.inv)
    (s : Sec (G.obj S.X₃) U) (r : Sec (K.obj (F.obj T.X₃)) U)
    (he : action (rightDerivedBoundary h G) U s =
      action (K.map (rightDerivedBoundary k F) ≫
        (firstIso e hi T.X₁ ≪≫ (G.rightDerived 1).mapIso a).hom) U r) :
    lifts (G.map (H.map T.g))
      ((show Sec (G.obj (H.obj T.X₃)) U from action (G.map φ.τ₃) U s) -
        (show Sec (G.obj (H.obj T.X₃)) U from action (e.hom.app T.X₃) U r)) := by
  apply lift_sub_of_iso h (map_shortExact k H) φ G a w
  rw [he,action_comp,CategoryTheory.Iso.trans_hom,Functor.mapIso_hom,
    ← Category.assoc,boundary_firstIso,Category.assoc]

end RightBoundary

end ComplexGeometry
