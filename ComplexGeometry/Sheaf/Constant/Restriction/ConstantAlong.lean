module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantOpenClass
public import ANNS.ChapterII.CechBaseSingular

/-!
# Restriction from an open set to a map into it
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

variable {X Y : TopCat.{0}} {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX X P))
  (i : Y ⟶ X) {D V : Opens X}

abbrev constantAlong (h : ⊤ ≤ BaseMap.pre i D) :
    S (firstCycles J).obj D →+ Hs (GX Y P) 1 :=
  classAlong i (firstSyzygyRow_shortExact J) (BaseMap.constant i P) h

theorem constantAlong_res (hv : ⊤ ≤ BaseMap.pre i V) (e : V ≤ D)
    (s : S (firstCycles J).obj D) :
    constantAlong J i hv (res _ e s) =
      constantAlong J i (hv.trans (BaseMap.mono i e)) s := by
  exact classAlong_res i (firstSyzygyRow_shortExact J) (BaseMap.constant i P) hv e s

theorem constantAlong_comp {Z : TopCat.{0}} (k : Z ⟶ Y) (h : ⊤ ≤ BaseMap.pre i D)
    (s : S (firstCycles J).obj D) :
    BaseMap.pullConstant k P 1 (constantAlong J i h s) =
      constantAlong J (k ≫ i) (BaseMap.mono k h) s := by
  have hc : BaseMap.compose i (BaseMap.constant i P) k (BaseMap.constant k P) =
      BaseMap.constant (k ≫ i) P := by
    ext U t
    rfl
  change BaseMap.pullSheaf k (BaseMap.constant k P) 1
    (classAlong i (firstSyzygyRow_shortExact J) (BaseMap.constant i P) h s) = _
  have ht := classAlong_comp i (firstSyzygyRow_shortExact J) (BaseMap.constant i P) k
    (BaseMap.constant k P) h s
  rw [hc] at ht
  exact ht

theorem pullConstant_openClass (k : Y ⟶ TopCat.of D) (s : S (firstCycles J).obj D) :
    BaseMap.pullConstant k P 1 (openClass J D s) =
      constantAlong J (k ≫ Trace.incl (D : Set X)) (D := D)
        (BaseMap.mono k (Trace.top_le_tr (Set.Subset.refl (D : Set X)))) s := by
  exact constantAlong_comp J (Trace.incl (D : Set X)) k
    (Trace.top_le_tr (Set.Subset.refl (D : Set X))) s

end DirectImage

end ComplexGeometry
