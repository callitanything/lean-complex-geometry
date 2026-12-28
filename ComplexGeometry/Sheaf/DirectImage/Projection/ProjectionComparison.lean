module

public import ComplexGeometry.Sheaf.InverseImage.Along.ProjectionAlong
public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlongSquare

/-!
# Comparing the fibre classes of two local representatives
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
  {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) {b : B} (hi : ∀ z, p (i z) = b)
  {G H : AbSheaf Z} (a : T.X₁ ⟶ (BaseMap.push i).obj G)
  (d : F ⟶ (BaseMap.push i).obj H) (k : G ⟶ H)
  {D : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false

theorem classAlong_compare (e : u.τ₁ ≫ d = a ≫ (BaseMap.push i).map k)
    (hb : b ∈ D) (s : S T.X₃.obj (Opens.comap p D)) (t : S R.X₃.obj (Opens.comap p D))
    (eqn : ((BaseMap.push (TopCat.ofHom p)).map u.τ₃ ≫
        firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) s =
      ((BaseMap.push (TopCat.ofHom p)).map v.τ₃ ≫
        firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) t) :
    classAlong i hR (v.τ₁ ≫ d) (top_le_tube p i hi hb) t =
      Sheaf.H.map k 1 (classAlong i hT a (top_le_tube p i hi hb) s) := by
  let w := top_le_tube p i hi hb
  have hr := classAlong_of_id i hR (firstSyzygyRow_shortExact K) v (v.τ₁ ≫ d) d rfl w t
  have ht := classAlong_square i hT (firstSyzygyRow_shortExact K) u a d k e w s
  have he : (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D)
      (u.τ₃.hom.app (op (Opens.comap p D)) s) =
      (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D)
      (v.τ₃.hom.app (op (Opens.comap p D)) t) := by
    exact eqn
  have hc := projectedClass_eq p K i hi d hb _ _ he
  change classAlong i (firstSyzygyRow_shortExact K) d w
      (u.τ₃.hom.app (op (Opens.comap p D)) s) =
    classAlong i (firstSyzygyRow_shortExact K) d w
      (v.τ₃.hom.app (op (Opens.comap p D)) t) at hc
  exact hr.symm.trans (hc.symm.trans ht)

end DirectImage

end ComplexGeometry
