module

public import Mathlib.Topology.Sheaves.Stalks
public import ANNS.ChapterII.CechBaseDerived
import ANNS.ChapterII.CompactTraceNaturality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantInclusion

/-!
# Inverse image of a direct image along the inclusion of a subspace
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

variable {X : TopCat.{0}} (Z : Set X) {F : TopCat.Sheaf AddCommGrpCat.{0} X}
  {G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Z)}

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a sheaf back to a subspace after pushing it forward
recovers the original sheaf. No closedness hypothesis is required. -/
theorem isIso_adjoint_inclusion (u : F ≅ (BaseMap.push (Trace.incl Z)).obj G) :
    IsIso (BaseMap.adjoint (Trace.incl Z) u.hom) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro z
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let i := Trace.incl Z
  let a := BaseMap.adjoint i u.hom
  let m := (TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of Z) z).map a.hom
  let k := TopCat.Presheaf.stalkPushforward AddCommGrpCat i G.obj z
  let q := (TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := X) z.val).map u.hom.hom
  let : IsIso k := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat
    (show Topology.IsInducing i from Topology.IsInducing.subtypeVal) G.obj z
  have hm (t : ↥(TopCat.Presheaf.stalk F.obj z.val)) :
      m ((Trace.onStalk Z F z).hom t) = k (q t) := by
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj t
    dsimp only [m, a, q, k]
    rw [Trace.onStalk_germ, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply]
    have hsec (s : S F.obj U) :
        BaseMap.sec i (BaseMap.unit i F) U s = Trace.onSec Z F U s := by
      unfold Trace.onSec
      rw [Trace.unit_eq]
      rfl
    have hc := BaseMap.sec_unit i u.hom U s
    rw [hsec] at hc
    rw [← hc]
    exact (TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat i G.obj U z hz _).symm
  have ha : Function.Bijective (Trace.onStalk Z F z).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hq : Function.Bijective q := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hk : Function.Bijective k := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := ha.surjective x
    obtain ⟨y, rfl⟩ := ha.surjective y
    apply congrArg (Trace.onStalk Z F z).hom
    apply hq.injective
    apply hk.injective
    simpa only [← hm] using hxy
  · intro y
    obtain ⟨x, hx⟩ := (hk.comp hq).surjective y
    exact ⟨(Trace.onStalk Z F z).hom x, (hm x).trans hx⟩

end DirectImage

end ComplexGeometry
