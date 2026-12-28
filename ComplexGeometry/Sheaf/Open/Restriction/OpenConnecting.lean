module

public import ComplexGeometry.Sheaf.InverseImage.Along.ConnectingAlong
public import ANNS.ChapterII.CompactOpenComparison

/-!
# The connecting map on an open subspace
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

open ANNS.ChapterII.OrderedCech.Comparison.Along
open CategoryTheory.Limits CategoryTheory.Abelian

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : TopCat.{0}} {T : ShortComplex (AbSheaf X)}
  (hT : T.ShortExact) (D : Opens X)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive
attribute [local instance] has_ext enough

theorem bijective_along_open (F : AbSheaf X) :
    Function.Bijective (along (Trace.incl (D : Set X)) F (D := D)
      (Trace.top_le_tr (Set.Subset.refl (D : Set X)))) := by
  convert restrictOpen_bijective D F using 1
  funext x
  change res _ _ (BaseMap.sec (Trace.incl (D : Set X))
    (BaseMap.unit (Trace.incl (D : Set X)) F) D x) =
      res _ _ (Trace.onSec (D : Set X) F D x)
  congr 1
  unfold Trace.onSec
  rw [Trace.unit_eq]
  rfl

abbrev openConnecting :=
  alongConnecting (Trace.incl (D : Set X)) hT (D := D)
    (Trace.top_le_tr (Set.Subset.refl (D : Set X)))

theorem openConnecting_eq_zero_iff (s : S T.X₃.obj D) :
    openConnecting hT D s = 0 ↔
      ∃ t : S T.X₂.obj D, T.g.hom.app (op D) t = s := by
  let : PreservesFiniteLimits (BaseMap.inv (Trace.incl (D : Set X))) := BaseMap.left _
  let : PreservesFiniteColimits (BaseMap.inv (Trace.incl (D : Set X))) := BaseMap.right _
  let : (BaseMap.inv (Trace.incl (D : Set X))).Additive := BaseMap.additive _
  let : (BaseMap.inv (Trace.incl (D : Set X))).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  constructor
  · intro hs
    change connectingS (hT.map_of_exact (BaseMap.inv (Trace.incl (D : Set X)))) 0
      ((BaseMap.atTop _).symm (along (Trace.incl (D : Set X)) T.X₃
        (Trace.top_le_tr (Set.Subset.refl (D : Set X))) s)) = 0 at hs
    obtain ⟨y, hy⟩ := connectingS_kernel
      (hT.map_of_exact (BaseMap.inv (Trace.incl (D : Set X)))) _ hs
    obtain ⟨t, ht⟩ := (bijective_along_open D T.X₂).2 (BaseMap.atTop _ y)
    refine ⟨t, ?_⟩
    apply (bijective_along_open D T.X₃).1
    apply (BaseMap.atTop _).symm.injective
    rw [along_map]
    have hn := Sheaf.H.equiv₀_symm_naturality
      (isTerminalTop (α := Opens (TopCat.of (D : Set X))))
      ((BaseMap.inv (Trace.incl (D : Set X))).map T.g)
      (along (Trace.incl (D : Set X)) T.X₂
        (Trace.top_le_tr (Set.Subset.refl (D : Set X))) t)
    rw [← hn, ht, AddEquiv.symm_apply_apply]
    exact hy
  · rintro ⟨t, rfl⟩
    exact alongConnecting_boundary _ hT _ t

theorem surjective_openConnecting [T2Space ↥D] [ParacompactSpace ↥D]
    [CategoryTheory.Injective T.X₂] :
    Function.Surjective (openConnecting hT D) := by
  let : PreservesFiniteLimits (BaseMap.inv (Trace.incl (D : Set X))) := BaseMap.left _
  let : PreservesFiniteColimits (BaseMap.inv (Trace.incl (D : Set X))) := BaseMap.right _
  let : (BaseMap.inv (Trace.incl (D : Set X))).Additive := BaseMap.additive _
  let : (BaseMap.inv (Trace.incl (D : Set X))).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  intro z
  let h : (T.map (BaseMap.inv (Trace.incl (D : Set X)))).ShortExact := hT.map_of_exact (BaseMap.inv (Trace.incl (D : Set X)))
  have hzero := open_acyclic D T.X₂ 0
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ h z (hzero.elim _ _) rfl
  obtain ⟨s, hs⟩ := (bijective_along_open D T.X₃).2 (BaseMap.atTop _ y)
  refine ⟨s, ?_⟩
  change connectingS h 0 ((BaseMap.atTop _).symm
    (along (Trace.incl (D : Set X)) T.X₃ (Trace.top_le_tr (Set.Subset.refl (D : Set X))) s)) = z
  rw [hs]
  have he := (BaseMap.atTop (T.map (BaseMap.inv (Trace.incl (D : Set X)))).X₃).symm_apply_apply y
  exact (congrArg (connectingS h 0) he).trans hy

end DirectImage

end ComplexGeometry
