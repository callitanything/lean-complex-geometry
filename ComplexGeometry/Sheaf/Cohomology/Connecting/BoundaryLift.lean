module

import ComplexGeometry.Algebra.Homological.Boundary.BoundaryNaturality
public import Oka.GrauertClasses
public import ComplexGeometry.Algebra.Homological.Boundary.DerivedBoundary

/-!
# Local lifting after comparison of connecting morphisms
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u

open TopologicalSpace Oka.Transfer Oka.Grauert

namespace RightBoundary

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact)
  (φ : S ⟶ T)
  (F : C ⥤ SheafOfModules.{0} R) [F.Additive] [PreservesFiniteLimits F]
  {U : Opens Y} {x : Y}

/-- Equal boundary sections have locally liftable difference. -/
theorem lift_sub_of_eq (s : Sec (F.obj S.X₃) U) (t : Sec (F.obj T.X₃) U)
    (he : action (rightDerivedBoundary h F ≫ (F.rightDerived 1).map φ.τ₁) U s =
      action (rightDerivedBoundary k F) U t) :
    lifts (F.map T.g) (action (F.map φ.τ₃) U s - t) := by
  rw [rightDerivedBoundary_naturality h k φ F, ← action_comp] at he
  have hz : action (rightDerivedBoundary k F) U (action (F.map φ.τ₃) U s - t) = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr he)
  exact (Oka.Transfer.exact_iff _).mp (map_exact_rightDerivedBoundary k F) U _ hz

theorem lift_sub_of_iso (e : T.X₁ ≅ S.X₁) (w : φ.τ₁ = e.inv)
    (s : Sec (F.obj S.X₃) U) (t : Sec (F.obj T.X₃) U)
    (he : action (rightDerivedBoundary h F) U s =
      action (rightDerivedBoundary k F ≫ (F.rightDerived 1).map e.hom) U t) :
    lifts (F.map T.g) (action (F.map φ.τ₃) U s - t) := by
  apply lift_sub_of_eq h k φ F
  rw [w, ← action_comp, he, action_comp, Category.assoc, ← (F.rightDerived 1).map_comp,
    e.hom_inv_id, (F.rightDerived 1).map_id, Category.comp_id]

end RightBoundary

end ComplexGeometry
