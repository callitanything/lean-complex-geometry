/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/CompactSupport/DirectedUnion.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
public import TauCeti.Topology.Category.TopCat.Opens

/-!
# Cohomology with compact supports of a directed union of open sets

Extension along the inclusions of open subsets makes `V ↦ Hⁿ_c(V)` a functor on the open subsets of
a Hausdorff space `X` (`TopCat.compactSupportCohomologyOpens`), with a cocone to `Hⁿ_c(X)`
(`TopCat.compactSupportCohomologyOpensCocone`). If `X` is the union of a directed family of open
sets `U i`, then `Hⁿ_c(X)` is the colimit of the groups `Hⁿ_c(U i)`
(`TopCat.isColimitCompactSupportCohomologyOpensCocone`).

Both halves of the proof rest on compactness. A class of `Hⁿ_c(X)` comes from `Hⁿ(X, X ∖ K)` for
some compact `K`, and `K` lies in some `U i`, so the class is extended from `Hⁿ_c(U i)`
(`TopCat.exists_compactSupportCohomologyExtend_eq`,
`TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top`). A class of `Hⁿ_c(U i)` whose
extension vanishes dies in some `Hⁿ(X, X ∖ L)` with `L` compact, and `L` lies in some `U j` with
`i ≤ j`; excision for the compact set `L` inside `U j` shows that the class already vanishes in
`Hⁿ_c(U j)`
(`TopCat.compactSupportCohomologyι_eq_zero_of_restrict_eq_zero`,
`TopCat.exists_compactSupportCohomologyExtend_map_eq_zero_of_iSup_eq_top`).

This is the step of the proof of Poincaré duality that passes to increasing unions of open subsets
of a manifold.

## Main definitions and results

* `TopCat.compactSupportCohomologyOpens`: the functor `V ↦ Hⁿ_c(V)` on the open subsets of `X`.
* `TopCat.compactSupportCohomologyExtend_toTopCat_map_comp`: for opens `V ≤ W`, extending a class
  from `V` to `X` is extending it to `W` and then to `X`.
* `TopCat.compactSupportCohomologyOpensCocone`: its cocone to `Hⁿ_c(X)`, by extension.
* `TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top` and
  `TopCat.exists_compactSupportCohomologyExtend_map_eq_zero_of_iSup_eq_top`: the description of the
  elements of the colimit over a directed open cover.
* `TopCat.isColimitCompactSupportCohomologyOpensCocone`: `Hⁿ_c(X) = colim_i Hⁿ_c(U i)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, step (3) of the proof of Lemma 3.36 (compactly supported cohomology of an
  increasing union of open sets is the direct limit).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opens

universe v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C] {R : C}
  {k : Type v} [Ring k] [Linear k C] {M : C} {X : TopCat.{v}}

/-! ### Open subsets -/

variable [T2Space X]

/-! ### Directed unions -/

variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {U : ι → Opens X}

/-- **Every compactly supported class of a directed open union comes from a member.** -/
theorem exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top (hU : Monotone U)
    (hcover : ⨆ i, U i = ⊤) {n : ℕ} (x : X.compactSupportCohomology R k M n) :
    ∃ i z, compactSupportCohomologyExtend (U i).isOpenEmbedding n z = x := by
  obtain ⟨K, -, y, rfl⟩ := exists_compactSupportCohomologyι_eq x ⊥
  obtain ⟨i, hi⟩ := Compacts.exists_subset_of_iSup_eq_top hU.directed_le hcover K
  obtain ⟨z, hz⟩ := exists_compactSupportCohomologyExtend_eq (U i).isOpenEmbedding
    (fun x hx ↦ ⟨⟨x, hi hx⟩, rfl⟩) y
  exact ⟨i, z, hz⟩

end TopCat
