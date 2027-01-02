module

import ComplexGeometry.Topology.Cohomology.Evaluation.CochainNaturality
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstCohomology
public import ANNS.ChapterI.UCTNatural
public import ComplexGeometry.Topology.Cohomology.Evaluation.CochainEvaluation

/-!
# Degree-one characters for the quotient of singular cocycles

The evaluation map itself is bijective. This includes arbitrary torsion
coefficients and does not require path connectedness or finite generation.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

open ANNS.AlgebraicTopology ANNS.ChainCohomology

universe u

variable (X A : Type u) [TopologicalSpace X] [AddCommGroup A]

/-- Degree-one characters in the quotient model of singular cohomology. -/
def cohomologyOneEquiv :
    SingularCohomology X A 1 ≃+ (FirstHomology X →+ A) :=
  (singularCohomologyEquiv X A 1).symm.toAddEquiv.trans (FirstCohomology.characters A X)

theorem cohomologyOneEquiv_apply (α : SingularCohomology X A 1) (z : FirstHomology X) :
    cohomologyOneEquiv X A α z = evaluation (integralSingularComplex X) A 1 α z := by
  let β := (singularCohomologyEquiv X A 1).symm α
  have he := TopCat.singularKroneckerEquivOne_apply
    (R := integerCoefficients.{u}) (TopCat.of X) (ModuleCat.of.{u} ℤ A) β
  have h := congrArg (fun q ↦ q.hom z) he
  have h' := evaluation_singularCohomologyEquiv A 1 X β z
  change (FirstCohomology.characters A X β) z =
    evaluation (integralSingularComplex X) A 1 α z
  calc
    (FirstCohomology.characters A X β) z =
        ((TopCat.of X).singularKronecker ℤ 1 β).hom z := h
    _ = evaluation (integralSingularComplex X) A 1
        ((singularCohomologyEquiv X A 1) β) z := h'.symm
    _ = evaluation (integralSingularComplex X) A 1 α z := by
      rw [show (singularCohomologyEquiv X A 1) β = α from
        (singularCohomologyEquiv X A 1).apply_symm_apply α]

section Pullback

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (G : Type) [AddCommGroup G]

theorem cohomologyOneEquiv_pullback (f : C(X, Y)) (α : SingularCohomology Y G 1) :
    cohomologyOneEquiv X G (singularPullback G f 1 α) =
      (cohomologyOneEquiv Y G α).comp (FirstHomology.map f) := by
  let β := (singularCohomologyEquiv Y G 1).symm α
  have hn := singularCohomologyEquiv_pullback (A := G) f 1 β
  have hh : (singularCohomologyEquiv X G 1).symm (singularPullback G f 1 α) =
      FirstCohomology.map G f β := by
    apply (singularCohomologyEquiv X G 1).injective
    simpa [β] using hn.symm
  change FirstCohomology.characters G X
    ((singularCohomologyEquiv X G 1).symm (singularPullback G f 1 α)) = _
  rw [hh, FirstCohomology.characters_map]
  rfl

theorem injective_singularPullback_one {f : C(X, Y)} (hf : Function.Surjective (FirstHomology.map f)) :
    Function.Injective (singularPullback G f 1) := by
  intro α β h
  apply (cohomologyOneEquiv Y G).injective
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  have hh := congrArg (fun z ↦ cohomologyOneEquiv X G z x) h
  simpa only [cohomologyOneEquiv_pullback, AddMonoidHom.comp_apply] using hh

theorem surjective_firstHomology_iff_injective_singularPullback_one (f : C(X, Y)) :
    Function.Surjective (FirstHomology.map f) ↔
      ∀ (H : Type) [AddCommGroup H], Function.Injective (singularPullback H f 1) := by
  constructor
  · intro hf H _
    exact injective_singularPullback_one H hf
  · intro h
    apply (FirstCohomology.surjective_firstHomology_iff f).mpr
    intro H _ α β hab
    apply (singularCohomologyEquiv Y H 1).injective
    apply h H
    rw [← singularCohomologyEquiv_pullback, ← singularCohomologyEquiv_pullback]
    exact congrArg (singularCohomologyEquiv X H 1) hab

end Pullback

end ComplexGeometry.Singular
