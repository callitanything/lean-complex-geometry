module

public import ComplexGeometry.Algebra.Homological.Resolution.RowResolution
public import ComplexGeometry.Algebra.Homological.Boundary.DerivedConnecting

/-!
# Naturality of the horseshoe comparisons at both ends
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact) (φ : S ⟶ T)

open HomologicalComplex

def rowsMap : rows h ⟶ rows k :=
  ShortComplex.homMk
    ((π₁.mapHomologicalComplex _).map (rowLift h k φ))
    ((π₂.mapHomologicalComplex _).map (rowLift h k φ))
    ((π₃.mapHomologicalComplex _).map (rowLift h k φ))
    ((NatTrans.mapHomologicalComplex π₁Toπ₂ _).naturality (rowLift h k φ))
    ((NatTrans.mapHomologicalComplex π₂Toπ₃ _).naturality (rowLift h k φ))

theorem rowsMap_first_zero :
    (first h).ι.f 0 ≫ (rowsMap h k φ).τ₁.f 0 = φ.τ₁ ≫ (first k).ι.f 0 := by
  change (augmentation h π₁).f 0 ≫ _ = _ ≫ (augmentation k π₁).f 0
  rw [augmentation_f_zero,augmentation_f_zero]
  exact congrArg ShortComplex.Hom.τ₁ (rowLift_zero h k φ)

theorem rowsMap_last_zero :
    (last h).ι.f 0 ≫ (rowsMap h k φ).τ₃.f 0 = φ.τ₃ ≫ (last k).ι.f 0 := by
  change (augmentation h π₃).f 0 ≫ _ = _ ≫ (augmentation k π₃).f 0
  rw [augmentation_f_zero,augmentation_f_zero]
  exact congrArg ShortComplex.Hom.τ₃ (rowLift_zero h k φ)

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] (q : ℕ)

def mappedRowsMap : mapped h F ⟶ mapped k F :=
  (F.mapHomologicalComplex (ComplexShape.up ℕ)).mapShortComplex.map (rowsMap h k φ)

theorem firstIso_inv_naturality :
    (firstIso h F q).inv ≫ (F.rightDerived q).map φ.τ₁ =
      homologyMap (mappedRowsMap h k φ F).τ₁ q ≫ (firstIso k F q).inv :=
  InjectiveResolution.isoRightDerivedObj_inv_naturality φ.τ₁ (first h) (first k)
    (rowsMap h k φ).τ₁ (rowsMap_first_zero h k φ) F q

theorem lastIso_hom_naturality :
    (F.rightDerived q).map φ.τ₃ ≫ (lastIso k F q).hom =
      (lastIso h F q).hom ≫ homologyMap (mappedRowsMap h k φ F).τ₃ q :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality φ.τ₃ (last h) (last k)
    (rowsMap h k φ).τ₃ (rowsMap_last_zero h k φ) F q

end InjectiveHorseshoe

end ComplexGeometry
