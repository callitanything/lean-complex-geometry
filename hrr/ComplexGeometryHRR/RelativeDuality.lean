module

public import ComplexGeometryHRR.IntegerRelative
public import ComplexGeometryHRR.KroneckerPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import AtiyahSinger.Topology.SingularHomologyEvaluation
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

@[expose] public section

open CategoryTheory AtiyahSinger
namespace IndexInterop
noncomputable section

theorem relative_duality (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (A : Set X) (n : ℕ)
    (a : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
      (singularCoefficient R) R (singularCoefficient R) n)
    (z : relativeSingularHomology R A n) :
    singularCochainHomologyEvaluation R (relativeSingularChains R A) n
      ((relativeCohomologyIso R A n).hom a) z =
    ((TopPair.ofSubset (X := TopCat.of X) A).singularKronecker R n a).hom
      ((relativeHomologyIso R A n).hom z) := by
  rw [TopPair.singularKronecker_def]
  exact (singularCochainHomologyEvaluation_naturality R _ _ (relativeIso R A).hom n a z).symm.trans
    (kronecker_agrees R _ n a _)

theorem integral_duality (L : Linear ℤ (ModuleCat.{0} ℤ))
    {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (z : relativeSingularHomology ℤ A n) :
    letI := L
    ∀ a : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
      (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) n,
      singularCochainHomologyEvaluation ℤ (relativeSingularChains ℤ A) n
        ((integerIso L A n).hom a) z =
      ((TopPair.ofSubset (X := TopCat.of X) A).singularKronecker ℤ n a).hom
        ((relativeHomologyIso ℤ A n).hom z) := by
  rw [linearity_eq L]
  exact fun a ↦ relative_duality ℤ A n a z

end
end IndexInterop
