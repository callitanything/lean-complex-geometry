/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/CWComplex/Classical/Map.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# Cellular maps of relative CW complexes

A cellular map preserves the skeletal filtration of a relative CW complex. This condition
ensures that the map restricts to each skeleton and to each consecutive skeletal pair, the
restrictions used to act on cellular chains, with commuting squares inducing commuting skeletal
restrictions (`TauCeti.skeletonMap_comm`, `TauCeti.skeletonMap_univ_comm`). On `Set.univ`,
`TauCeti.isCellular_univ_iff` characterizes cellularity via `Set.MapsTo` on skeleta. A map carrying
the base into the base and the characteristic map of every cell onto the characteristic map of a
cell of the same dimension is cellular (`TauCeti.isCellular_of_map_eq`,
`TauCeti.isCellular_univ_of_map_eq`, `TauCeti.isCellular_univ_of_cwComplex_of_map_eq`).

The mathematical source is Hatcher, *Algebraic Topology*, Section 2.2.
-/

public section

open CategoryTheory Metric Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {X Y Z : Type w} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
  {D : Set X} {E : Set Y} {F : Set Z}
  (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E]

/-- A map of relative CW complexes is cellular if it preserves every stage of the skeletal
filtration. In particular, it sends the base (stage zero) into the target base. -/
abbrev IsCellular (f : TopCat.of C ⟶ TopCat.of C') : Prop :=
  ∀ n : ℕ, Set.MapsTo f
    {x : C | x.val ∈ skeletonLT C (n : ℕ∞)}
    {y : C' | y.val ∈ skeletonLT C' (n : ℕ∞)}

variable {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

variable (C'' : Set Z) [RelCWComplex C'' F]
  {g : TopCat.of C' ⟶ TopCat.of C''} (hg : IsCellular C' C'' g)

end TauCeti
