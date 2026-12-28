/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/LimUnder.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Order.Filter.Map
public import Mathlib.Topology.Defs.Filter

/-!
# Limits of functions along a filter

`Filter.limUnder l f` depends only on the germ of `f` along `l`: functions which agree eventually
along `l` have the same `limUnder` (`Filter.limUnder_congr`). This holds for the junk value too,
so no convergence hypothesis is needed. Similarly, precomposing with a map pushes forward the
underlying filter (`Filter.limUnder_comp`). Two functions which converge to the same limits along
`l` have the same `limUnder` (`Filter.limUnder_congr_of_tendsto_iff`), with no separation
hypothesis: `limUnder` is chosen from the set of limits.
-/

open scoped Topology

public section

namespace Filter

/-- Functions which agree eventually along `l` have the same limit along `l`. -/
theorem limUnder_congr {α X : Type*} [TopologicalSpace X] [Nonempty X] {l : Filter α}
    {f g : α → X} (h : f =ᶠ[l] g) : limUnder l f = limUnder l g :=
  congrArg lim (map_congr h)

end Filter
