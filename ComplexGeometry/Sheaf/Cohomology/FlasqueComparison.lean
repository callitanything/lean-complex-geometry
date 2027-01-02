module

import ComplexGeometry.Sheaf.Cohomology.Connecting.ConnectingComparison
import ComplexGeometry.Sheaf.Cohomology.FlasqueRestriction
public import ANNS.ChapterII.LerayLocalLifts
public import Mathlib.Topology.Sheaves.Flasque

/-!
# Comparison of boundary relations on every open subspace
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

variable {X : TopCat.{0}} {T R : ShortComplex (AbSheaf X)}
  (hT : T.ShortExact) (hR : R.ShortExact) (u : T ⟶ R)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

variable [IsIso u.τ₁] (D : Opens X)

include hT hR

theorem comparison_boundary_iff (s : S T.X₃.obj D) :
    (∃ z : S R.X₂.obj D, R.g.hom.app (op D) z = u.τ₃.hom.app (op D) s) ↔
      ∃ t : S T.X₂.obj D, T.g.hom.app (op D) t = s := by
  let f := (BaseMap.inv (Trace.incl (D : Set X))).map u.τ₁
  let e := asIso f
  have hleft (x : Hs ((BaseMap.inv (Trace.incl (D : Set X))).obj T.X₁) 1) :
      Sheaf.H.map e.inv 1 (Sheaf.H.map e.hom 1 x) = x := by
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  have hinj : Function.Injective (Sheaf.H.map e.hom 1) := by
    intro x y hxy
    exact (hleft x).symm.trans ((congrArg (Sheaf.H.map e.inv 1) hxy).trans (hleft y))
  rw [← openConnecting_eq_zero_iff hR D, ← openConnecting_eq_zero_iff hT D,
    openConnecting_natural hT hR u D]
  exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

theorem comparison_lift (hf : TopCat.Sheaf.IsFlasque T.X₂) (s : S R.X₃.obj D) :
    ∃ (t : S T.X₃.obj D) (z : S R.X₂.obj D),
      R.g.hom.app (op D) z = s - u.τ₃.hom.app (op D) t := by
  let f := (BaseMap.inv (Trace.incl (D : Set X))).map u.τ₁
  let e := asIso f
  obtain ⟨t, ht⟩ := surjective_openConnecting_of_flasque hT D hf
    (Sheaf.H.map e.inv 1 (openConnecting hR D s))
  have he : openConnecting hR D (u.τ₃.hom.app (op D) t) = openConnecting hR D s := by
    rw [openConnecting_natural hT hR u D, ht]
    change Sheaf.H.map e.hom 1 (Sheaf.H.map e.inv 1 (openConnecting hR D s)) = _
    rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  refine ⟨t, ?_⟩
  apply (openConnecting_eq_zero_iff hR D _).mp
  rw [map_sub, he, sub_self]

end DirectImage

end ComplexGeometry
