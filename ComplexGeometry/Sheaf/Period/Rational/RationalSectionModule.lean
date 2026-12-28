module

public import ComplexGeometry.Sheaf.Period.Rational.RationalSections
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Rational scalars on the sections of the derived direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

attribute [local instance] push_leftExact push_additive enough has_ext

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

/-- Multiplication in the coefficient sheaf before deriving the functor. -/
def rationalScalar (X : Type) [TopologicalSpace X] (c : ℚ) :
    GX (TopCat.of X) ℚ ⟶ GX (TopCat.of X) ℚ :=
  coefficient _ (c • LinearMap.id)

theorem rationalScalar_one (X : Type) [TopologicalSpace X] :
    rationalScalar X 1 = 𝟙 _ := by
  ext W s
  apply Subtype.ext
  funext x
  change (1 : ℚ) * s.val x = s.val x
  exact one_mul _

theorem rationalScalar_add (X : Type) [TopologicalSpace X] (c d : ℚ) :
    rationalScalar X (c + d) = rationalScalar X c + rationalScalar X d := by
  ext W s
  apply Subtype.ext
  funext x
  change (c + d) * s.val x = c * s.val x + d * s.val x
  exact add_mul _ _ _

theorem rationalScalar_mul (X : Type) [TopologicalSpace X] (c d : ℚ) :
    rationalScalar X (c * d) = rationalScalar X d ≫ rationalScalar X c := by
  ext W s
  apply Subtype.ext
  funext x
  change (c * d) * s.val x = c * (d * s.val x)
  exact mul_assoc _ _ _

variable (p : C(X, B)) (U : Opens B)

instance rationalFirstSectionsSMul : SMul ℚ (rationalFirstSections p U) where
  smul c := (((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map
    (rationalScalar X c)).hom.app (op U)

instance rationalFirstSectionsModule : Module ℚ (rationalFirstSections p U) := by
  let : (injectiveResolutions (AbSheaf (TopCat.of X))).Additive := by
    constructor
    intro A B f g
    change (HomotopyCategory.quotient _ _).map (InjectiveResolution.desc (f + g) _ _) =
      (HomotopyCategory.quotient _ _).map (InjectiveResolution.desc f _ _) +
        (HomotopyCategory.quotient _ _).map (InjectiveResolution.desc g _ _)
    rw [← Functor.map_add]
    apply HomotopyCategory.eq_of_homotopy
    apply InjectiveResolution.descHomotopy (f + g)
    all_goals simp [Preadditive.comp_add, Functor.map_add]
  let : ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).Additive := by
    unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    infer_instance
  apply Module.ofMinimalAxioms
  · intro c x y
    exact ((((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map
      (rationalScalar X c)).hom.app (op U)).hom.map_add x y
  · intro c d x
    change ((((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map
      (rationalScalar X (c + d))).hom.app (op U)) x = _
    rw [rationalScalar_add, Functor.map_add]
    rfl
  · intro c d x
    change ((((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map
      (rationalScalar X (c * d))).hom.app (op U)) x = _
    rw [rationalScalar_mul, Functor.map_comp]
    rfl
  · intro x
    change ((((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map
      (rationalScalar X 1)).hom.app (op U)) x = x
    rw [rationalScalar_one]
    have hi := ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).map_id (GX (TopCat.of X) ℚ)
    rw [hi]
    rfl

end DirectImage

end ComplexGeometry
