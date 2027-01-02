module

import ComplexGeometry.Fibration.Tube.Comparison.ProjectionTube
import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlongSquare
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong

/-!
# Comparing local representatives on every map into a smaller tube
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] (p : C(X, B))
  {T R : ShortComplex (AbSheaf (TopCat.of X))}
  (hT : T.ShortExact) (hR : R.ShortExact)
  {F : AbSheaf (TopCat.of X)} (K : InjectiveResolution F)
  (u : T ⟶ firstSyzygyRow K) (v : R ⟶ firstSyzygyRow K)
  {D : Opens B} {b : B}

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false in
theorem exists_tube_classAlong_compare (hb : b ∈ D)
    (s : S T.X₃.obj (Opens.comap p D)) (t : S R.X₃.obj (Opens.comap p D))
    (eqn : ((BaseMap.push (TopCat.ofHom p)).map u.τ₃ ≫
        firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) s =
      ((BaseMap.push (TopCat.ofHom p)).map v.τ₃ ≫
        firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) t) :
    ∃ V : Opens B, V ≤ D ∧ b ∈ V ∧
      ∀ {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) (_ : ⊤ ≤ BaseMap.pre i (Opens.comap p V))
        {G : AbSheaf Z} (d : F ⟶ (BaseMap.push i).obj G)
        (w : ⊤ ≤ BaseMap.pre i (Opens.comap p D)),
        classAlong i hT (u.τ₁ ≫ d) w s = classAlong i hR (v.τ₁ ≫ d) w t := by
  have he : (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D)
      (u.τ₃.hom.app (op (Opens.comap p D)) s) =
      (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D)
      (v.τ₃.hom.app (op (Opens.comap p D)) t) := eqn
  obtain ⟨V, hVD, hbV, hc⟩ := exists_tube_classAlong_eq p K hb _ _ he
  refine ⟨V, hVD, hbV, ?_⟩
  intro Z i wi G d w
  have hs := classAlong_of_id i hT (firstSyzygyRow_shortExact K) u (u.τ₁ ≫ d) d rfl w s
  have ht := classAlong_of_id i hR (firstSyzygyRow_shortExact K) v (v.τ₁ ≫ d) d rfl w t
  exact hs.symm.trans ((hc i wi d w).trans ht)

end DirectImage

end ComplexGeometry
