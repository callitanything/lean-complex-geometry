module

public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
public import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalExact

/-!
# First cohomology on the fibre only depends on the projected section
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

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] (p : C(X, B))
  {F : AbSheaf (TopCat.of X)} (K : InjectiveResolution F)
  {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X) {b : B} (hi : ∀ z, p (i z) = b)
  {G : AbSheaf Z} (a : F ⟶ (BaseMap.push i).obj G) {D : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false

include hi in
theorem top_le_tube (h : b ∈ D) :
    ⊤ ≤ BaseMap.pre i (Opens.comap p D) := by
  intro z _
  change p (i z) ∈ D
  rw [hi]
  exact h

def projectedClass (h : b ∈ D) :
    S (firstCycles K).obj (Opens.comap p D) →+ Hs G 1 :=
  classAlong i (firstSyzygyRow_shortExact K) a (top_le_tube p i hi h)

theorem projectedClass_eq_zero (h : b ∈ D) (s : S (firstCycles K).obj (Opens.comap p D))
    (hs : (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) s = 0) :
    projectedClass p K i hi a h s = 0 := by
  obtain ⟨V, e, hbV, t, ht⟩ :=
    exists_local_preimage (firstProjection_exact K (BaseMap.push (TopCat.ofHom p))) s hs b h
  let ev : Opens.comap p V ≤ Opens.comap p D := fun _ hx ↦ e hx
  change (toFirstCycles K).hom.app (op (Opens.comap p V)) t =
    res (firstCycles K).obj ev s at ht
  have hh := classAlong_boundary i (firstSyzygyRow_shortExact K) a
    (top_le_tube p i hi hbV) t
  change classAlong i (firstSyzygyRow_shortExact K) a (top_le_tube p i hi hbV)
    ((toFirstCycles K).hom.app (op (Opens.comap p V)) t) = 0 at hh
  rw [ht] at hh
  have hr := classAlong_res i (firstSyzygyRow_shortExact K) a
    (top_le_tube p i hi hbV) ev s
  change classAlong i (firstSyzygyRow_shortExact K) a (top_le_tube p i hi hbV)
    (res (firstCycles K).obj ev s) = projectedClass p K i hi a h s at hr
  exact hr ▸ hh

theorem projectedClass_eq (h : b ∈ D) (s t : S (firstCycles K).obj (Opens.comap p D))
    (e : (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) s =
      (firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D) t) :
    projectedClass p K i hi a h s = projectedClass p K i hi a h t := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply projectedClass_eq_zero p K i hi a h
  change ((firstProjection K (BaseMap.push (TopCat.ofHom p))).hom.app (op D)).hom (s - t) = 0
  rw [map_sub, e, sub_self]

end DirectImage

end ComplexGeometry
