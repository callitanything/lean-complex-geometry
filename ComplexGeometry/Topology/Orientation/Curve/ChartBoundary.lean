module

public import Mathlib.CategoryTheory.Abelian.Basic
public import ComplexGeometry.Topology.Orientation.Curve.CircleOrientation
public import ComplexGeometry.Topology.Orientation.Curve.CircleCoordinate
public import Mathlib.LinearAlgebra.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart

/-!
# Local orientations on curves and counterclockwise circles
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Metric TauCeti

namespace ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X] [T1Space X]
  (e : OpenPartialHomeomorph X ℂ) {x : X} (hx : x ∈ e.source)

/-- Pass to the local pair in the plane, take the connecting morphism,
then project radially to the unit circle. -/
def chartBoundary :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of X))).singularHomology integerCoefficients.{0} 2 ≅
      ((singularHomologyFunctor (ModuleCat ℤ) 1).obj integerCoefficients.{0}).obj
        (TopCat.of (sphere (0 : ℂ) 1)) :=
  singularHomologyComplSingletonIso integerCoefficients.{0} e hx 1 ≪≫
    (reducedSingularHomologySuccIso integerCoefficients.{0} 0).app (TopCat.of (sphere (0 : ℂ) 1))

/-- The boundary of the generator selected by the oriented chart has
winding number minus one for the usual parametrization of the circle. -/
theorem chartBoundary_localOrientation :
    (chartBoundary e hx).hom
      (e.localOrientationOfOrientedChart hx Complex.orientation
        (n := 1) Complex.finrank_real_complex).val = -positiveTurn := by
  let s := reducedSingularHomologySphereIsoOfOrientation integerCoefficients.{0}
    (n := 1) Complex.orientation Complex.finrank_real_complex
  let i := (reducedSingularHomologySuccIso integerCoefficients.{0} 0).app (TopCat.of (sphere (0 : ℂ) 1))
  let j := singularHomologyComplSingletonIso integerCoefficients.{0} e hx 1
  apply (ModuleCat.mono_iff_injective (i.symm ≪≫ s).hom).mp inferInstance
  erw [Iso.trans_hom, Iso.symm_hom]
  erw [map_neg]
  have ht : (i.inv ≫ s.hom) positiveTurn = ULift.up (-1 : ℤ) := sphereIsoOfOrientation_expLoop
  erw [ht, show ULift.up (-1 : ℤ) = -(ULift.up.{0} (1 : ℤ)) from rfl, neg_neg]
  have hh := ConcreteCategory.congr_hom ((j ≪≫ s).inv_hom_id) (ULift.up 1)
  erw [← ConcreteCategory.comp_apply, chartBoundary, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  erw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    singularHomologyComplSingletonIsoOfOrientation_inv]
  exact hh

/-- Expression using the ordinary relative boundary. -/
theorem chartBoundary_hom :
    (chartBoundary e hx).hom =
      (singularHomologyComplSingletonIsoOfChart integerCoefficients.{0} e hx 2).hom ≫
        (TopPair.ofSubset ({e x}ᶜ : Set (TopCat.of ℂ))).singularHomologyδ
          integerCoefficients.{0} 2 1 rfl ≫
        ((singularHomologyFunctor (ModuleCat ℤ) 1).obj integerCoefficients.{0}).map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (e x)).toFun) := by
  erw [chartBoundary, Iso.trans_hom, singularHomologyComplSingletonIso_hom,
    Category.assoc, Category.assoc, Iso.app_hom, reducedSingularHomologySuccIso_hom,
    (reducedSingularHomologyι integerCoefficients.{0} 1).naturality,
    TopPair.reducedSingularHomologyδ_comp_ι_assoc]
  rfl

end ComplexGeometry.Singular
