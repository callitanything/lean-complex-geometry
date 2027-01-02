module

import ComplexGeometry.Sheaf.Cohomology.Connecting.ConnectingComparison
public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong

/-!
# Naturality on a fiber with a change of coefficients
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

set_option backward.isDefEq.respectTransparency false

variable {X Y : TopCat.{0}} (i : Y ⟶ X)
  {T R : ShortComplex (AbSheaf X)} (hT : T.ShortExact)
  (hR : R.ShortExact) (u : T ⟶ R)
  {G H : AbSheaf Y} (a : T.X₁ ⟶ (BaseMap.push i).obj G)
  (d : R.X₁ ⟶ (BaseMap.push i).obj H)
  {D : Opens X}

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

theorem classAlong_square (k : G ⟶ H) (e : u.τ₁ ≫ d = a ≫ (BaseMap.push i).map k)
    (h : ⊤ ≤ BaseMap.pre i D) (s : S T.X₃.obj D) :
    classAlong i hR d h (u.τ₃.hom.app (op D) s) =
      Sheaf.H.map k 1 (classAlong i hT a h s) := by
  change Sheaf.H.map (BaseMap.adjoint i d) 1
      (alongConnecting i hR h (u.τ₃.hom.app (op D) s)) =
    Sheaf.H.map k 1 (Sheaf.H.map (BaseMap.adjoint i a) 1 (alongConnecting i hT h s))
  rw [alongConnecting_natural hT hR u, ← Sheaf.H.map_comp_apply,
    ← Sheaf.H.map_comp_apply, BaseMap.adjoint_square i a d u.τ₁ k e]

theorem classAlong_of_id (d' : R.X₁ ⟶ (BaseMap.push i).obj G) (e : u.τ₁ ≫ d' = a) (h : ⊤ ≤ BaseMap.pre i D)
    (s : S T.X₃.obj D) :
    classAlong i hR d' h (u.τ₃.hom.app (op D) s) = classAlong i hT a h s := by
  have he : u.τ₁ ≫ d' = a ≫ (BaseMap.push i).map (𝟙 G) := by
    calc
      u.τ₁ ≫ d' = a := e
      _ = a ≫ (BaseMap.push i).map (𝟙 G) := by
        rw [(BaseMap.push i).map_id G, Category.comp_id]
  have hh := classAlong_square i hT hR u a d' (𝟙 G) he h s
  simpa only [Sheaf.H.map_id_apply] using hh

end DirectImage

end ComplexGeometry
