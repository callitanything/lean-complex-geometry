module

public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveHorseshoe
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Connecting morphisms for right derived functors
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)

open HomologicalComplex

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] (q : ℕ)

def firstIso : (F.rightDerived q).obj S.X₁ ≅ (mapped h F).X₁.homology q :=
  (first h).isoRightDerivedObj F q

def middleIso : (F.rightDerived q).obj S.X₂ ≅ (mapped h F).X₂.homology q :=
  (middle h).isoRightDerivedObj F q

def lastIso : (F.rightDerived q).obj S.X₃ ≅ (mapped h F).X₃.homology q :=
  (last h).isoRightDerivedObj F q

theorem first_comm :
    (firstIso h F q).hom ≫ homologyMap (mapped h F).f q =
      (F.rightDerived q).map S.f ≫ (middleIso h F q).hom :=
  (InjectiveResolution.isoRightDerivedObj_hom_naturality S.f (first h) (middle h)
    (leftMap h) (leftMap_zero h) F q).symm

theorem last_comm :
    (middleIso h F q).hom ≫ homologyMap (mapped h F).g q =
      (F.rightDerived q).map S.g ≫ (lastIso h F q).hom :=
  (InjectiveResolution.isoRightDerivedObj_hom_naturality S.g (middle h) (last h)
    (rightMap h) (rightMap_zero h) F q).symm

end InjectiveHorseshoe

open InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] (q : ℕ)

/-- The connecting morphism obtained from a termwise split resolution
of the short exact sequence. -/
def rightDerivedδ : (F.rightDerived q).obj S.X₃ ⟶ (F.rightDerived (q+1)).obj S.X₁ :=
  (lastIso h F q).hom ≫ (mapped_shortExact h F).δ q (q+1) rfl ≫
    (firstIso h F (q+1)).inv

theorem rightDerivedδ_comm :
    (lastIso h F q).hom ≫ (mapped_shortExact h F).δ q (q+1) rfl =
      rightDerivedδ h F q ≫ (firstIso h F (q+1)).hom := by
  simp [rightDerivedδ]

end ComplexGeometry
