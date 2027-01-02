module

public import ComplexGeometryHRR.RelativeClass
public import ComplexGeometry.Topology.Cohomology.Linear.CohomologyLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.CategoryTheory.Linear.Int

@[expose] public section

open CategoryTheory AtiyahSinger
namespace IndexInterop
noncomputable section

abbrev IntegerLinearity := Linear ℤ (ModuleCat.{0} ℤ)
abbrev coefficientLinearity : IntegerLinearity := ModuleCat.instLinear

theorem linearity_eq (L : IntegerLinearity) : L = coefficientLinearity :=
  Subsingleton.elim _ _

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def integerIso (L : Linear ℤ (ModuleCat.{0} ℤ)) (U : Set A) (n : ℕ) :
    letI := L
    (TopPair.ofSubset (X := TopCat.of A) U).singularCohomology
      (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) n ≅
    relativeSingularCohomology ℤ U n := by
  rw [linearity_eq L]
  exact relativeCohomologyIso ℤ U n

theorem integer_natural (L : Linear ℤ (ModuleCat.{0} ℤ))
    {U : Set A} {V : Set B} (f : C(A,B)) (hf : Set.MapsTo f U V) (n : ℕ) :
    letI := L
    (integerIso L V n).hom ≫ relativeSingularCohomologyPullback ℤ f hf n =
      TopPair.singularCohomologyMap (subsetMap f hf) n ≫ (integerIso L U n).hom := by
  rw [linearity_eq L]
  exact pull_relative ℤ f hf n

def integerAbs (L : Linear ℤ (ModuleCat.{0} ℤ)) (A : Type) [TopologicalSpace A] (n : ℕ) :
    letI := L
    (TopCat.of A).singularCohomology (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) n ≅
    singularCohomology ℤ A n :=
  eqToIso (congrArg (fun J : IntegerLinearity ↦
    @TopCat.singularCohomology _ _ _ _ (singularCoefficient ℤ) ℤ _ J
      (singularCoefficient ℤ) (TopCat.of A) n) (linearity_eq L))

theorem integer_forget (L : Linear ℤ (ModuleCat.{0} ℤ)) (U : Set A) (n : ℕ) :
    letI := L
    (integerIso L U n).hom ≫ relativeSingularCohomologyToOrdinary ℤ U n =
      (TopPair.ofSubset (X := TopCat.of A) U).singularCohomologyπ
        (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) n ≫
        (integerAbs L A n).hom := by
  rw [linearity_eq L]
  refine Eq.trans (forget_relative ℤ U n) ?_
  exact (Category.comp_id _).symm

theorem integer_abs_natural (L : Linear ℤ (ModuleCat.{0} ℤ)) (f : C(A,B)) (n : ℕ) :
    letI := L
    (integerAbs L B n).hom ≫ singularCohomologyPullback ℤ f n =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n ≫ (integerAbs L A n).hom := by
  rw [linearity_eq L]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end
end IndexInterop
