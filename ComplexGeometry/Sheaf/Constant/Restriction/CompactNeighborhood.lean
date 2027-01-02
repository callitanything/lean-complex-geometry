module

import ComplexGeometry.Sheaf.Cohomology.Compact.CompactConstant
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductConstant
public import ANNS.ChapterII.CechBaseSingular

/-!
# Vanishing of a degree-one constant class near a compact subset
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.DirectImage

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enough has_ext

variable {X P : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [AddCommGroup P]

/-- The map to the compact subset is sheaf cohomology restriction. No
local contractibility of that subset is required. -/
theorem exists_open_pullConstant_eq_zero {Z : Set X} (hZ : IsCompact Z)
    {a : Hs (GX (TopCat.of X) P) 1}
    (h : BaseMap.pullConstant (Trace.incl (X := TopCat.of X) Z) P 1 a = 0) :
    ∃ U : Opens X, Z ⊆ (U : Set X) ∧
      BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (U : Set X)) P 1 a = 0 := by
  let J := injectiveResolution (GX (TopCat.of X) P)
  let D : Opens X := ⊤
  let : CompactSpace ↥D := isCompact_iff_compactSpace.mp isCompact_univ
  let p : C(↥D,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨s,hs⟩ := surjective_openClass J D (BaseMap.pullConstant (TopCat.ofHom p) P 1 a)
  have he (S : Set X) (e : S ⊆ (D : Set X)) :
      BaseMap.pullConstant (Trace.incl (X := TopCat.of X) S) P 1 a =
        constantAlong J (Trace.incl (X := TopCat.of X) S) (Trace.top_le_tr e) s := by
    let f := ContinuousMap.inclusion e
    change BaseMap.pullConstant (TopCat.ofHom (p.comp f)) P 1 a = _
    rw [pullConstant_comp, ← hs]
    exact pullConstant_openClass J (TopCat.ofHom f) s
  rw [he Z (subset_univ _)] at h
  obtain ⟨U,hU,e,t,ht⟩ := (constantAlong_eq_zero_iff hZ J (subset_univ _) s).mp h
  refine ⟨U,hU,?_⟩
  rw [he U e, ← constantAlong_res J (Trace.incl (X := TopCat.of X) (U : Set X))
    (Trace.top_le_tr (Set.Subset.refl (U : Set X))) e]
  exact (openClass_eq_zero_iff J U _).mpr ⟨t,ht⟩

end ComplexGeometry.DirectImage
