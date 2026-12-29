/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialComplex/Realization/Subcomplex.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

/-!
# Subcomplexes in the weak realization topology

An inclusion of abstract simplicial complexes realizes to a closed embedding, without a
finiteness or local-finiteness hypothesis. Thus a subcomplex has exactly the subspace topology
inside the larger polyhedron. This permits closed subcomplexes to be used as local models and
as the fixed parts of geometric deformations.

Closedness in the weak topology is tested on each closed simplex. On any one simplex, a
subcomplex meets it in finitely many faces. This finite-face argument proves that inclusion
sends every closed subset to a closed subset, even when the whole complex is infinite.

For a precomplex, its polyhedron is the subset of ambient realization points whose supports
are its faces. The closed-set and continuity criteria apply to this actual subset, so links
and deletions introduce no extra vertices. Continuity into an arbitrary topological space
is determined by restriction to the subcomplex's closed simplices.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (polyhedra and their weak topology).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*} {K L : AbstractSimplicialComplex ι}

/-- The support of every point of a face of a precomplex is itself a face of that
precomplex, even when the precomplex omits ambient vertices. -/
theorem support_faceInclusion_mem {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ L.toPreAbstractSimplicialComplex) {σ : Finset ι} (hσ : σ ∈ P)
    (x : StandardSimplex σ) : (faceInclusion L ⟨σ, hP hσ⟩ x).val.support ∈ P := by
  rw [faceInclusion_val]
  exact P.isRelLowerSet_faces.mem_of_le hσ (StandardSimplex.support_subset x)
    (by simpa only [faceInclusion_val] using
      L.isRelLowerSet_faces.prop_of_mem (support_mem L (faceInclusion L ⟨σ, hP hσ⟩ x)))

end AbstractSimplicialComplex
