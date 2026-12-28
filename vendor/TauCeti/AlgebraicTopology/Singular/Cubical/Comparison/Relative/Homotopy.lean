/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Relative/Homotopy.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic

/-!
# The relative cubical comparison as a chain homotopy equivalence

The natural acyclic-models homotopies preserve the chains of every subspace. Descending
both of them gives `TopPair.cubicalSingularRelHomotopyEquiv`: the specified relative
comparison maps are inverse up to specified chain homotopies, not just on homology.
The quotient equations characterize the homotopy operators, and their naturality shows
that the equivalence is compatible with maps of pairs. The construction reuses
`Homotopy.descCokernel` and `TauCeti.cubicalToSingularCompHomotopy`.

`TopPair.Homotopy.cubicalChainComplexMap` transports a homotopy of pairs through this
comparison to a homotopy of relative cubical chain maps. No cubical prism construction
or additional assumptions on the subspace are needed.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953).
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe u

namespace TopPair

variable (k : Type u) [Ring k]

/-- The comparison from relative cubical to relative simplicial chains is natural. -/
@[reassoc]
theorem cubicalToSingularRel_naturality {P P' : TopPair.{u}} (f : P ⟶ P') :
    cubicalChainComplexMap k f ≫ cubicalToSingularRel k P' =
      cubicalToSingularRel k P ≫ P.singularChainComplexMap f (ModuleCat.of k k) := by
  apply coequalizer.hom_ext
  rw [π_cubicalChainComplexMap_assoc, π_cubicalToSingularRel_assoc,
    π_cubicalToSingularRel, (cubicalToSingular k).naturality_assoc,
    singularRelπ_naturality]

end TopPair

namespace TopPair.Homotopy

variable {P P' : TopPair.{u}} {f g : P ⟶ P'}

end TopPair.Homotopy
