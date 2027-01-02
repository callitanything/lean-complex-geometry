module

import ComplexGeometry.Topology.Cohomology.Rational.CoordinatePullback
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
public import ComplexGeometry.Topology.Cohomology.Rational.CochainRestriction
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Cup products in period coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open CategoryTheory AlgebraicTopology Singular RationalCohomology
open scoped MonoidalCategory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- In degree one use the coordinates for the comparison with holomorphic
classes. Retain the original rational degree two group as target. -/
def periodCup (X : Type) [TopologicalSpace X] :
    RationalCohomology X 1 →ₗ[ℚ] RationalCohomology X 1 →ₗ[ℚ] RationalCohomology X 2 :=
  let c := (rationalCochainCoordinates X 1).symm.toLinearMap
  (rationalCup X 1 1).compl₁₂ c c

theorem periodCup_apply (x y : RationalCohomology X 1) :
    periodCup X x y = rationalCup X 1 1
      ((rationalCochainCoordinates X 1).symm x) ((rationalCochainCoordinates X 1).symm y) := rfl

theorem periodCup_pullback (f : C(X,Y)) (x y : RationalCohomology Y 1) :
    periodCup X (pullback f 1 x) (pullback f 1 y) = pullback f 2 (periodCup Y x y) := by
  have hc (u : RationalCohomology Y 1) :
      (rationalCochainCoordinates X 1).symm (pullback f 1 u) =
        pullback f 1 ((rationalCochainCoordinates Y 1).symm u) := by
    apply (rationalCochainCoordinates X 1).injective
    rw [LinearEquiv.apply_symm_apply,rationalCochainCoordinates_pullback,
      LinearEquiv.apply_symm_apply]
  rw [periodCup_apply,periodCup_apply,hc,hc]
  exact TopCat.singularCup_naturality (TopCat.ofHom f) ℚ
    (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom 1 1 2 rfl _ _

end ComplexGeometry
