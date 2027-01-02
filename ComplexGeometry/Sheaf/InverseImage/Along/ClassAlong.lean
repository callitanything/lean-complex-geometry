module

import ComplexGeometry.Sheaf.InverseImage.Along.AlongComposite
public import ANNS.ChapterII.CechBaseFunctor
public import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingAlong

/-!
# Classes obtained by restricting a connecting map along a continuous map
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X Y Z : TopCat.{0}} (i : Y ⟶ X)
  {T : ShortComplex (AbSheaf X)} (hT : T.ShortExact)
  {G : AbSheaf Y} (a : T.X₁ ⟶ (BaseMap.push i).obj G)
  {V D : Opens X}

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

def classAlong (h : ⊤ ≤ BaseMap.pre i D) : S T.X₃.obj D →+ Hs G 1 :=
  (Sheaf.H.map (BaseMap.adjoint i a) 1).comp (alongConnecting i hT h)

theorem classAlong_res (hv : ⊤ ≤ BaseMap.pre i V) (e : V ≤ D) (s : S T.X₃.obj D) :
    classAlong i hT a hv (res T.X₃.obj e s) =
      classAlong i hT a (hv.trans (BaseMap.mono i e)) s := by
  change Sheaf.H.map (BaseMap.adjoint i a) 1
    (alongConnecting i hT hv (res T.X₃.obj e s)) = _
  rw [alongConnecting_res]
  rfl

theorem classAlong_boundary (h : ⊤ ≤ BaseMap.pre i D) (s : S T.X₂.obj D) :
    classAlong i hT a h (T.g.hom.app (op D) s) = 0 := by
  change Sheaf.H.map (BaseMap.adjoint i a) 1
    (alongConnecting i hT h (T.g.hom.app (op D) s)) = 0
  rw [alongConnecting_boundary, map_zero]

theorem classAlong_comp (k : Z ⟶ Y) {H : AbSheaf Z}
    (b : G ⟶ (BaseMap.push k).obj H) (h : ⊤ ≤ BaseMap.pre i D) (s : S T.X₃.obj D) :
    BaseMap.pullSheaf k b 1 (classAlong i hT a h s) =
      classAlong (k ≫ i) hT (BaseMap.compose i a k b) (BaseMap.mono k h) s := by
  change BaseMap.pullSheaf k b 1
    (Sheaf.H.map (BaseMap.adjoint i a) 1
      (connectingS (hT.map_of_exact (BaseMap.inv i)) 0
        ((BaseMap.atTop _).symm (along i T.X₃ h s)))) = _
  rw [BaseMap.pullSheaf_square k (through i k T.X₁) b (BaseMap.adjoint i a)
    (BaseMap.adjoint (k ≫ i) (BaseMap.compose i a k b)) (through_square i k a b)]
  rw [BaseMap.pullSheaf_delta k (hT.map_of_exact (BaseMap.inv i))
    (hT.map_of_exact (BaseMap.inv (k ≫ i)))
    (through i k T.X₁) (through i k T.X₂) (through i k T.X₃)
    (through_naturality i k T.f) (through_naturality i k T.g)]
  rw [BaseMap.pullSheaf_section, sec_through]
  rfl

end DirectImage

end ComplexGeometry
