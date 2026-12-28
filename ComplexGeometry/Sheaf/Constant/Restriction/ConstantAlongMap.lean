module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantAlong
public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlongSquare

/-!
# Changing constant coefficients after restricting a class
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

variable {X Z : TopCat.{0}} {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX X P))
  {D : Opens X} (i : Z ⟶ X) (w : ⊤ ≤ BaseMap.pre i D)
  {G : AbSheaf Z} (k : GX Z P ⟶ G)

theorem classAlong_constant_map (s : S (firstCycles J).obj D) :
    classAlong i (firstSyzygyRow_shortExact J)
        (BaseMap.constant i P ≫ (BaseMap.push i).map k) w s =
      Sheaf.H.map k 1 (constantAlong J i w s) := by
  have h := classAlong_square i (firstSyzygyRow_shortExact J)
    (firstSyzygyRow_shortExact J) (𝟙 (firstSyzygyRow J))
    (BaseMap.constant i P) (BaseMap.constant i P ≫ (BaseMap.push i).map k) k
    (by simp) w s
  change classAlong i (firstSyzygyRow_shortExact J)
    (BaseMap.constant i P ≫ (BaseMap.push i).map k) w s =
      Sheaf.H.map k 1 (constantAlong J i w s) at h
  exact h

end DirectImage

end ComplexGeometry
