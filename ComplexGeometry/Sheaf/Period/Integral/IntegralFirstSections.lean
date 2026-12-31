module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge

/-!
# Integral sections and their values with the standard resolution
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
  (p : C(X, B)) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

abbrev integralFirstSections (U : Opens B) :=
  ↥(S (constantImage p ℤ 1).obj U)

abbrev integralFirstRestrict (e : V ≤ U) :
    integralFirstSections p U →+ integralFirstSections p V :=
  res (constantImage p ℤ 1).obj e

variable [T2Space X] (hp : IsProperMap p)

abbrev integralFirstValue (b : B) (hb : b ∈ U) :
    integralFirstSections p U →+ fiberCohomology p b ℤ :=
  constantValue p (injectiveResolution (GX (TopCat.of X) ℤ)) hp b hb

theorem integralFirstValue_restrict (e : V ≤ U) (b : B) (hb : b ∈ V)
    (s : integralFirstSections p U) :
    integralFirstValue p hp b hb (integralFirstRestrict p e s) =
      integralFirstValue p hp b (e hb) s := by
  exact constantValue_res p (injectiveResolution (GX (TopCat.of X) ℤ)) hp b e hb s

include hp in
theorem integralFirstValue_ext {s t : integralFirstSections p U}
    (h : ∀ (b : B) (hb : b ∈ U), integralFirstValue p hp b hb s = integralFirstValue p hp b hb t) :
    s = t := by
  exact constantValue_ext p (injectiveResolution (GX (TopCat.of X) ℤ)) hp h

theorem integralFirstValue_eq_zero_iff (b : B) (hb : b ∈ U) (s : integralFirstSections p U) :
    integralFirstValue p hp b hb s = 0 ↔
      ∃ (V : Opens B) (e : V ≤ U), b ∈ V ∧ integralFirstRestrict p e s = 0 := by
  exact constantValue_eq_zero_iff p (injectiveResolution (GX (TopCat.of X) ℤ)) hp hb s

end ComplexGeometry
