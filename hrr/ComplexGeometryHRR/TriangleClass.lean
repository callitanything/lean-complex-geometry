module

public import ComplexGeometryHRR.TriangleEdges
public import ComplexGeometryHRR.GeneratorPair
public import ComplexGeometryHRR.BoundaryOnSimplex
public import ComplexGeometry.Topology.Cohomology.Evaluation.SubsetEvaluation

@[expose] public section

open CategoryTheory HomologicalComplex AtiyahSinger
open ComplexGeometry.Singular
namespace IndexInterop
noncomputable section

theorem lift_simplex {X : Type} [TopologicalSpace X] (A : Set X)
    (s : (singularSet X).obj (Opposite.op (SimplexCategory.mk 2)))
    (c : relativeSingularCycles ℤ A 2)
    (hc : c.val = (relativeSingularChainsProjection ℤ A).f 2
      (((singularSet X).ιChainComplex (R := integerCoefficients) s).hom (ULift.up 1))) :
    ∃ v : ((subsetPair A).chainComplex integerCoefficients.{0}).cycles 2,
      ((subsetPair A).chainComplex integerCoefficients.{0}).iCycles 2 v =
        ((subsetPair A).chainComplexπ integerCoefficients.{0}).f 2
          (((singularSet X).ιChainComplex (R := integerCoefficients) s).hom (ULift.up 1)) ∧
      ((subsetPair A).chainComplex integerCoefficients.{0}).homologyπ 2 v =
        (relativeHomologyIso ℤ A 2).hom (relativeSingularCycleClass ℤ A 2 c) := by
  let C := relativeSingularChains ℤ A
  let F := (relativeIso ℤ A).hom
  let a : C.cycles 2 := (C.sc 2).moduleCatCyclesIso.inv c
  refine ⟨cyclesMap F 2 a, ?_, ?_⟩
  · have hi := ConcreteCategory.congr_hom (cyclesMap_i F 2) a
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hi
    refine hi.trans ?_
    have ha : C.iCycles 2 a = c.val :=
      ConcreteCategory.congr_hom (C.sc 2).moduleCatCyclesIso_inv_iCycles c
    rw [ha, hc]
    exact ConcreteCategory.congr_hom
      (congrArg (fun g ↦ g.f 2) (projection ℤ A)) _
  · have h := ConcreteCategory.congr_hom (homologyπ_naturality F 2) a
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
    have ha : C.homologyπ 2 a = relativeSingularCycleClass ℤ A 2 c :=
      ConcreteCategory.congr_hom (C.sc 2).moduleCatCyclesIso_inv_π c
    rw [ha] at h
    exact h.symm

abbrev planePair := TopPair.ofSubset (X := TopCat.of LiftPlane) ({0}ᶜ : Set LiftPlane)

def triangleClass : (planePair.singularHomology integerCoefficients.{0} 2 : ModuleCat.{0} ℤ) :=
  (relativeHomologyIso ℤ ({0}ᶜ : Set LiftPlane) 2).hom complexOrientationCycle.{0}

end
end IndexInterop
