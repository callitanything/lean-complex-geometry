/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialComplex/Realization/Finite.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Fintype.Powerset

/-!
# The topology of finite polyhedra

For a complex with finitely many faces, the weak topology of its realization agrees with
its barycentric-coordinate topology. In particular, the realization is compact and its
coordinate map into `ι → ℝ` is a closed embedding, so the realization is homeomorphic to its
coordinate image. This permits finite polyhedra, including finite local models of triangulated
manifolds, to be treated as ordinary coordinate subspaces.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (polyhedra and their topology).
-/

public section

noncomputable section

open Set TauCeti.SetLike
open scoped Set.Notation

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

variable (K : AbstractSimplicialComplex ι)

/-- A finite subcomplex occupies a compact subset of the weak realization. -/
theorem isCompact_setOf_support_mem {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ K.toPreAbstractSimplicialComplex) (hfin : L.faces.Finite) :
    IsCompact {x : Realization K | x.val.support ∈ L} := by
  let C : L.faces → Set (Realization K) :=
    fun σ => range (faceInclusion K ⟨σ.val, hL σ.property⟩)
  have : Finite L.faces := hfin.to_subtype
  have heq : {x : Realization K | x.val.support ∈ L} = ⋃ σ, C σ := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨x.val.support, hx⟩,
        ⟨⟨x.val, Realization.mem_convexHull_of_support_subset K x subset_rfl⟩,
          faceInclusion_mk_val _ _ _ _⟩⟩
    · intro hx
      obtain ⟨σ, y, rfl⟩ := mem_iUnion.mp hx
      exact support_faceInclusion_mem hL σ.property y
  rw [heq]
  exact isCompact_iUnion fun σ => isCompact_range (continuous_faceInclusion K ⟨σ.val,
      hL σ.property⟩)

/-- The weak realization of a complex with finitely many faces is compact. -/
theorem compactSpace_realization_of_finite_faces (hfin : K.faces.Finite) :
    CompactSpace (Realization K) := by
  have hc := K.isCompact_setOf_support_mem le_rfl hfin
  have heq : {x : Realization K | x.val.support ∈ K.toPreAbstractSimplicialComplex} = univ :=
    Set.eq_univ_of_forall fun x => support_mem K x
  rw [heq] at hc
  exact ⟨hc⟩

/-- The weak realization of a complex on a finite vertex type is compact. -/
instance instCompactSpaceRealization [Finite ι] (K : AbstractSimplicialComplex ι) :
    CompactSpace (Realization K) := by
  let := Fintype.ofFinite ι
  exact K.compactSpace_realization_of_finite_faces (Set.toFinite K.faces)

end AbstractSimplicialComplex
