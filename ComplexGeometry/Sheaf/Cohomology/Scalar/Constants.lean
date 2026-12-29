module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic

/-!
# The complex action on the locally constant sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SheafScalars

open CategoryTheory Opposite Module ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

variable (X : Type) [TopologicalSpace X]

/-- The usual scalar action on locally constant functions. -/
def constant : SheafScalars (GX (TopCat.of X) ℂ) where
  act c := coefficient (TopCat.of X) (c • LinearMap.id : ℂ →ₗ[ℤ] ℂ)
  add c d := by
    ext U s
    apply Subtype.ext
    funext x
    exact add_smul c d (s.val x)
  mul c d := by
    ext U s
    apply Subtype.ext
    funext x
    exact mul_smul c d (s.val x)
  one := by
    ext U s
    apply Subtype.ext
    funext x
    exact one_smul ℂ (s.val x)

theorem constant_act_apply (c : ℂ) (U : Opens X)
    (s : (GX (TopCat.of X) ℂ).obj.obj (op U)) (x : U) :
    (((constant X).act c).hom.app (op U) s).val x = c * s.val x := rfl

end ComplexGeometry.SheafScalars
