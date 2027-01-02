module

import ComplexGeometry.Topology.Cohomology.Rational.RestrictedClasses
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import ANNS.ChapterII.SingularEdgeSpaces
public import ComplexGeometry.Topology.Cohomology.Rational.OrdinaryCocycles

/-!
# Pullback and restriction of rational cochains to integral simplices
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate
open HomologicalComplex
open AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} (f : C(X,Y))

set_option backward.isDefEq.respectTransparency false in
theorem rationalCocycle_pullback (a : (rationalCochains Y).cycles n) :
    rationalCocycle (X := X) (cyclesMap (TopCat.singularCochainComplexMap
      (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom f)) n a) =
    ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge.restrict
      (TopCat.toSSet.map (TopCat.ofHom f)) n (rationalCocycle a) := by
  apply Subtype.ext
  funext s
  change _ = (rationalCocycle a).val ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s)
  rw [rationalCocycle_apply,rationalCocycle_apply,moduleCat_iCycles_cyclesMap_apply]
  have hm := TopCat.singularCochainComplexMap_f_apply (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom f) n ((rationalCochains Y).iCycles n a)
  refine (congrArg (fun g : ((singularSet X).chainComplex (ModuleCat.of ℚ ℚ)).X n ⟶
      ModuleCat.of ℚ ℚ ↦ g ((singularSet X).ιChainComplex (R := ModuleCat.of ℚ ℚ) s 1)) hm).trans ?_
  have hi := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f
    (X := singularSet X) (Y := singularSet Y) (f := TopCat.toSSet.map (TopCat.ofHom f))
    (R := ModuleCat.of ℚ ℚ) s) 1
  exact congrArg ((rationalCochains Y).iCycles n a).hom hi

set_option backward.isDefEq.respectTransparency false in
theorem rationalCochainEquiv_pullback (x : RationalCohomology Y n) :
    rationalCochainEquiv X n (RationalCohomology.pullback f n x) =
      singularPullback ℚ f n (rationalCochainEquiv Y n x) := by
  obtain ⟨a,rfl⟩ := moduleCat_homologyπ_surjective (rationalCochains Y) n x
  change rationalCochainEquiv X n (homologyMap (TopCat.singularCochainComplexMap
    (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom f)) n _) =
      ordinaryPull (TopCat.ofHom f) ℚ n _
  rw [moduleCat_homologyMap_homologyπ,← ordinaryClass_rationalCocycle,
    ← ordinaryClass_rationalCocycle,ordinaryPull_class,rationalCocycle_pullback]

theorem rationalCochainCoordinates_pullback (x : RationalCohomology Y n) :
    rationalCochainCoordinates X n (RationalCohomology.pullback f n x) =
      RationalCohomology.pullback f n (rationalCochainCoordinates Y n x) := by
  apply (rationalCohomologyEquiv X n).injective
  rw [rationalCohomologyEquiv_coordinates,rationalCochainEquiv_pullback,
    ← rationalCohomologyEquiv_coordinates]
  exact (rationalCohomologyEquiv_pullback f _).symm

end ComplexGeometry.Singular
