/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Category/BasedTopPair.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Category.TopPair

/-!
# Based topological pairs

Relative homology is a functor on Mathlib's category `TopPair` of embeddings `A ↪ X`, with no
basepoint. Relative homotopy groups `π_n(X, A, a₀)` instead need a basepoint, and that basepoint
must lie in the subspace `A`: the boundary map `π_n(X, A, a₀) → π_{n-1}(A, a₀)` lands in a
homotopy group of `A` based at `a₀`. This file introduces the corresponding carrier.

A `TauCeti.BasedTopPair` is a `TopPair` together with an actual point of its subspace, and a
morphism of based pairs is a morphism of pairs whose subspace component preserves that point.
In particular the pair `(X, ∅)` admits no based structure, and no declaration chooses a point
from a bare pair.

## Main declarations

* `TauCeti.BasedTopPair`: a topological pair with a basepoint in its subspace.
* `TauCeti.BasedTopPair.Hom`: basepoint-preserving maps of pairs, forming the category
  `TauCeti.BasedTopPair` with faithful forgetful functor `TauCeti.BasedTopPair.forget` to
  `TopPair`.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

/-- A based topological pair: a topological pair `A ↪ X` together with a basepoint lying in the
subspace `A`. This is the carrier of relative homotopy groups `π_n(X, A, a₀)`. -/
structure BasedTopPair where
  /-- The underlying topological pair. -/
  pair : TopPair.{u}
  /-- The basepoint, a point of the subspace. -/
  basepoint : pair.snd

namespace BasedTopPair

variable {X Y Z : BasedTopPair.{u}}

end BasedTopPair

end TauCeti
