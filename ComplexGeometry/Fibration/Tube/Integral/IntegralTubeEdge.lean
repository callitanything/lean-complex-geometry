module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge

/-!
# From integral cohomology of the tube to a section over the base
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (U) [ParacompactSpace ↥(Opens.comap p U)]

abbrev integralTubeClasses :=
  Hs (GX (TopCat.of (Opens.comap p U)) ℤ) 1

/-- The class on a tube determines a section of the integral direct image. -/
abbrev integralTubeEdge :
    integralTubeClasses p U →+ integralFirstSections p U :=
  constantTubeEdge p (injectiveResolution (GX (TopCat.of X) ℤ)) U

theorem integralFirstValue_integralTubeEdge (b : U) (x : integralTubeClasses p U) :
    integralFirstValue p hp b.val b.property (integralTubeEdge p U x) =
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p b)) ℤ 1 x := by
  exact constantValue_constantTubeEdge p (injectiveResolution (GX (TopCat.of X) ℤ))
    U hp b.val b.property x

end ComplexGeometry
