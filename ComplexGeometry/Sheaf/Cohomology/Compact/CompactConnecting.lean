module

public import ANNS.ChapterII.CompactTraceTop
public import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingAlong
import ANNS.ChapterII.CompactTraceNaturality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Sheaf.Open.Restriction.OpenConnecting

/-!
# Vanishing of a connecting class along a compact subset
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

open CategoryTheory.Limits CategoryTheory.Abelian

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : TopCat.{0}} {Z : Set X} {D : Opens X}
  {T : ShortComplex (AbSheaf X)} (hT : T.ShortExact)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

theorem along_inclusion (F : AbSheaf X) (h : Z ⊆ (D : Set X)) :
    along (Trace.incl Z) F (D := D) (Trace.top_le_tr h) =
      Trace.restrictTop Z F D h := by
  ext x
  change res _ _ (BaseMap.sec (Trace.incl Z) (BaseMap.unit (Trace.incl Z) F) D x) =
    res _ _ (Trace.onSec Z F D x)
  congr 1
  unfold Trace.onSec
  rw [Trace.unit_eq]
  rfl

/-- A class which becomes zero on the compact subset is already a
boundary on an open neighborhood of that subset. -/
theorem alongConnecting_eq_zero_iff [Trace.PointSeparated Z] (hZ : IsCompact Z)
    (h : Z ⊆ (D : Set X)) (s : S T.X₃.obj D) :
    alongConnecting (Trace.incl Z) hT (D := D) (Trace.top_le_tr h) s = 0 ↔
      ∃ V : Opens X, Z ⊆ (V : Set X) ∧
        ∃ (e : V ≤ D) (t : S T.X₂.obj V), T.g.hom.app (op V) t = res T.X₃.obj e s := by
  let : PreservesFiniteLimits (BaseMap.inv (Trace.incl Z)) := BaseMap.left _
  let : PreservesFiniteColimits (BaseMap.inv (Trace.incl Z)) := BaseMap.right _
  let : (BaseMap.inv (Trace.incl Z)).Additive := BaseMap.additive _
  let : (BaseMap.inv (Trace.incl Z)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  constructor
  · intro hs
    change connectingS (hT.map_of_exact (BaseMap.inv (Trace.incl Z))) 0
      ((BaseMap.atTop _).symm (along (Trace.incl Z) T.X₃ (Trace.top_le_tr h) s)) = 0 at hs
    obtain ⟨y, hy⟩ := connectingS_kernel (hT.map_of_exact (BaseMap.inv (Trace.incl Z))) _ hs
    obtain ⟨W, hW, t, ht⟩ := Trace.sections_onto hZ T.X₂ (BaseMap.atTop _ y)
    let V : Opens X := W ⊓ D
    have hV : Z ⊆ (V : Set X) := fun x hx ↦ ⟨hW hx, h hx⟩
    let t' := res T.X₂.obj (show V ≤ W from inf_le_left) t
    let s' := res T.X₃.obj (show V ≤ D from inf_le_right) s
    have ht' : along (Trace.incl Z) T.X₂ (Trace.top_le_tr hV) t' = BaseMap.atTop _ y := by
      rw [along_inclusion]
      exact (Trace.restrictTop_res hV hW inf_le_left t).trans ht
    have he : along (Trace.incl Z) T.X₃ (Trace.top_le_tr hV)
        (T.g.hom.app (op V) t') = along (Trace.incl Z) T.X₃ (Trace.top_le_tr hV) s' := by
      rw [along_map, ht', along_res]
      apply (BaseMap.atTop _).symm.injective
      have hn := Sheaf.H.equiv₀_symm_naturality
        (isTerminalTop (α := Opens (TopCat.of Z))) ((BaseMap.inv (Trace.incl Z)).map T.g)
        (BaseMap.atTop _ y)
      change Sheaf.H.map ((BaseMap.inv (Trace.incl Z)).map T.g) 0
        ((BaseMap.atTop _).symm (BaseMap.atTop _ y)) = _ at hn
      rw [AddEquiv.symm_apply_apply] at hn
      exact hn.symm.trans hy
    have hz : Trace.restrictTop Z T.X₃ V hV
        (T.g.hom.app (op V) t' - s') = 0 := by
      rw [← along_inclusion, map_sub, he, sub_self]
    obtain ⟨P, hP, eP, hp⟩ := Trace.sections_zero hV _ hz
    refine ⟨P, hP, eP.trans inf_le_right, res T.X₂.obj eP t', ?_⟩
    have hn := ConcreteCategory.congr_hom (T.g.hom.naturality (homOfLE eP).op) t'
    change T.g.hom.app (op P) (res T.X₂.obj eP t') =
      res T.X₃.obj eP (T.g.hom.app (op V) t') at hn
    have hp' := hp
    rw [map_sub] at hp'
    apply sub_eq_zero.mp
    rw [hn]
    change res T.X₃.obj eP (T.g.hom.app (op V) t') -
      res T.X₃.obj eP (res T.X₃.obj inf_le_right s) = 0 at hp'
    rw [res_res] at hp'
    exact hp'
  · rintro ⟨V, hV, e, t, ht⟩
    rw [← alongConnecting_res (Trace.incl Z) hT (Trace.top_le_tr hV) e s, ← ht]
    exact alongConnecting_boundary (Trace.incl Z) hT _ t

end DirectImage

end ComplexGeometry
