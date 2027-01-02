module

import ComplexGeometry.Topology.Plane.ComplexEquator
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import ComplexGeometry.Topology.Orientation.Product.SphereSuspension
public import TauCeti.Topology.Circle.Degree

/-!
# The sphere coordinate of the positively oriented circle

For the basis one, i the suspended generator of reduced homology
gives the opposite of the counterclockwise loop.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Metric TauCeti

namespace ComplexGeometry.Singular

/-- The class of the usual counterclockwise loop. -/
def positiveTurn : FirstHomology Circle :=
  (hurewicz 1 (.of (.mk Circle.expLoop))).toAdd

theorem circleCoordinate_expLoop :
    (circleCoordinate integerCoefficients.{0} Complex.orthonormalBasisOneI).hom
      positiveTurn = ULift.up (-1 : ℤ) := by
  let e := reducedSingularHomologySphereIso integerCoefficients.{0} equatorBasis
  let j := (reducedSingularHomologyι integerCoefficients.{0} 0).app
    (TopCat.of (sphere (0 : (ℝ ∙ Complex.orthonormalBasisOneI (Fin.last 1))ᗮ) 1))
  apply (ModuleCat.mono_iff_injective (e.inv ≫ j)).mp inferInstance
  have he := ConcreteCategory.congr_hom
    (circleCoordinate_boundary integerCoefficients.{0} Complex.orthonormalBasisOneI) positiveTurn
  refine he.trans ?_
  let f := TopCat.ofHom (equatorHomotopyEquiv (E := ℂ) northPole).toFun
  let g := ((singularHomologyFunctor (ModuleCat ℤ) 0).obj integerCoefficients.{0}).map f
  refine (congrArg g mayerVietorisδ_expLoop).trans ?_
  have hp := ConcreteCategory.congr_hom (singularHomology₀Section_naturality
    integerCoefficients.{0} f ⟨1, one_mem_equatorialArcs⟩) (ULift.up 1)
  have hn := ConcreteCategory.congr_hom (singularHomology₀Section_naturality
    integerCoefficients.{0} f ⟨-1, neg_one_mem_equatorialArcs⟩) (ULift.up 1)
  rw [ConcreteCategory.comp_apply] at hp hn
  erw [map_sub, hp, hn, equator_apply_one, equator_apply_neg_one]
  erw [reducedSingularHomologySphereIso_inv_ι]
  rw [show ULift.up (-1 : ℤ) = -(ULift.up.{0} (1 : ℤ)) from rfl, map_neg]
  exact (neg_sub _ _).symm

end ComplexGeometry.Singular
