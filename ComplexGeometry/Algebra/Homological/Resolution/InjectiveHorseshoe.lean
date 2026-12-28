module

public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveColumns

/-!
# Compatible injective resolutions for a short exact sequence
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)

open HomologicalComplex

def first : InjectiveResolution S.X₁ :=
  resolution h π₁ fun T ↦ Injective.injective_under T.X₁

def middle : InjectiveResolution S.X₂ :=
  resolution h π₂ fun T ↦ inferInstanceAs
    (Injective (Injective.under T.X₁ ⊞ Injective.under T.X₃))

def last : InjectiveResolution S.X₃ :=
  resolution h π₃ fun T ↦ Injective.injective_under T.X₃

def leftMap : (first h).cocomplex ⟶ (middle h).cocomplex :=
  (NatTrans.mapHomologicalComplex π₁Toπ₂ _).app (complex h)

def rightMap : (middle h).cocomplex ⟶ (last h).cocomplex :=
  (NatTrans.mapHomologicalComplex π₂Toπ₃ _).app (complex h)

theorem leftMap_zero :
    (first h).ι.f 0 ≫ (leftMap h).f 0 = S.f ≫ (middle h).ι.f 0 := by
  change (augmentation h π₁).f 0 ≫ (splitRow S).f = S.f ≫ (augmentation h π₂).f 0
  rw [augmentation_f_zero,augmentation_f_zero]
  exact (inclusion h).comm₁₂

theorem rightMap_zero :
    (middle h).ι.f 0 ≫ (rightMap h).f 0 = S.g ≫ (last h).ι.f 0 := by
  change (augmentation h π₂).f 0 ≫ (splitRow S).g = S.g ≫ (augmentation h π₃).f 0
  rw [augmentation_f_zero,augmentation_f_zero]
  exact (inclusion h).comm₂₃

/-- The horseshoe complex is split exact in each cochain degree. -/
def rows : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (leftMap h) (rightMap h) (by
    ext n
    exact (term h n).zero)

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

abbrev mapped : ShortComplex (CochainComplex D ℕ) :=
  (rows h).map (F.mapHomologicalComplex (ComplexShape.up ℕ))

theorem mapped_shortExact : (mapped h F).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  exact ((splitting (syzygies h n).val).map F).shortExact

end InjectiveHorseshoe

end ComplexGeometry
