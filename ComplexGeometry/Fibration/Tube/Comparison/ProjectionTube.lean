module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong
import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalExact

/-!
# An equality in the first derived image holds on every map into a smaller tube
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
  {F : AbSheaf (TopCat.of X)} (K : InjectiveResolution F)
  {D : Opens B} {b : B}

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false in
theorem exists_tube_classAlong_eq (hb : b ∈ D)
    (s t : S (firstCycles K).obj (Opens.comap p D))
    (e : (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) s =
      (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) t) :
    ∃ V : Opens B, V ≤ D ∧ b ∈ V ∧
      ∀ {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) (_ : ⊤ ≤ BaseMap.pre i (Opens.comap p V))
        {G : AbSheaf Z} (a : F ⟶ (BaseMap.push i).obj G)
        (w : ⊤ ≤ BaseMap.pre i (Opens.comap p D)),
        classAlong i (firstSyzygyRow_shortExact K) a w s =
          classAlong i (firstSyzygyRow_shortExact K) a w t := by
  have he : (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) (s - t) = 0 := by
    change ((firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D)).hom (s - t) = 0
    rw [map_sub, e, sub_self]
  obtain ⟨V, eV, hbV, v, hv⟩ :=
    exists_local_preimage (firstProjection_exact K (BaseMap.push (TopCat.ofHom p))) (s - t) he b hb
  let ev : Opens.comap p V ≤ Opens.comap p D := fun _ hx ↦ eV hx
  change (toFirstCycles K).hom.app (op (Opens.comap p V)) v =
    res (firstCycles K).obj ev (s - t) at hv
  refine ⟨V, eV, hbV, ?_⟩
  intro Z i wV G a w
  have hh := classAlong_boundary i (firstSyzygyRow_shortExact K) a wV v
  change classAlong i (firstSyzygyRow_shortExact K) a wV
    ((toFirstCycles K).hom.app (op (Opens.comap p V)) v) = 0 at hh
  rw [hv] at hh
  have hr := classAlong_res i (firstSyzygyRow_shortExact K) a wV ev (s - t)
  have hz : classAlong i (firstSyzygyRow_shortExact K) a w (s - t) = 0 := by
    exact hr ▸ hh
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

end DirectImage

end ComplexGeometry
