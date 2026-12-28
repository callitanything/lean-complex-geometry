module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstPresentation
public import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalExact
public import ANNS.ChapterII.CechBaseConstant

/-!
# Presenting the first higher direct image of a constant sheaf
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

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))

open CategoryTheory.Limits

theorem push_leftExact : PreservesFiniteLimits (BaseMap.push (TopCat.ofHom p)) := by
  let := (BaseMap.adj (TopCat.ofHom p)).isRightAdjoint
  infer_instance

theorem push_additive : (BaseMap.push (TopCat.ofHom p)).Additive := by
  let := (BaseMap.adj (TopCat.ofHom p)).isRightAdjoint
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (BaseMap.push (TopCat.ofHom p))
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] push_leftExact push_additive enough has_ext

/-- The derived functor is taken in sheaves of abelian groups. -/
abbrev constantImage (A : Type) [AddCommGroup A] (n : ℕ) : AbSheaf (TopCat.of B) :=
  (((BaseMap.push (TopCat.ofHom p)).rightDerived n).obj (GX (TopCat.of X) A))

abbrev projection :
    (BaseMap.push (TopCat.ofHom p)).obj (firstCycles J) ⟶ constantImage p P 1 :=
  firstProjection J (BaseMap.push (TopCat.ofHom p))

theorem projection_epi : Epi (projection p J) := by
  exact firstProjection_epi J (BaseMap.push (TopCat.ofHom p))

end DirectImage

end ComplexGeometry
