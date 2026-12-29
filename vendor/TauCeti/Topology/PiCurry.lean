/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/PiCurry.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Currying and regrouping a tuple, topologically

A family of spaces indexed by a sigma type has the same sections as the curried family: the
equivalence `Equiv.piCurry` is a homeomorphism for the product topologies. Composing it with a
bijection between the sigma index and another index presents a tuple as a family of tuples.

Mathlib has `Homeomorph.piCurry` for a *product* index `X × Y`; the sigma-indexed version below is
what a varying family of index types needs.

Similarly, a family indexed by `Option ι` splits off its `none` component: the equivalence
`Equiv.piOptionEquivProd` is a homeomorphism. For cubes this identifies `I^(Option N)` with
`I × I^N`, a cube with one distinguished extra direction.

## Main declarations

* `TauCeti.piCurryHomeomorph`: `Equiv.piCurry` as a homeomorphism.
* `TauCeti.piSigmaHomeomorph`: uncurry a dependent family of families and reindex it along an
  equivalence from its sigma index.
* `TauCeti.piSigmaConstHomeomorph`: along an explicit equivalence from a sigma index, a
  homeomorphism between a family of tuples and a tuple in a fixed space.
* `TauCeti.piOptionEquivProdHomeomorph`: `Equiv.piOptionEquivProd` as a homeomorphism, with
  `TauCeti.update_piOptionEquivProdHomeomorph_symm_some` for changing a `some` component.
-/

public section

namespace TauCeti

/-- **Splitting off the `none` component.** A family indexed by `Option ι` is its `none`
component together with the family of its `some` components: `Equiv.piOptionEquivProd` as a
homeomorphism. -/
def piOptionEquivProdHomeomorph {ι : Type*} (Y : Option ι → Type*)
    [∀ i, TopologicalSpace (Y i)] : (∀ i, Y i) ≃ₜ Y none × ∀ i : ι, Y (some i) where
  toEquiv := Equiv.piOptionEquivProd
  continuous_toFun :=
    (continuous_apply none).prodMk (continuous_pi fun i => continuous_apply (some i))
  continuous_invFun := continuous_pi fun o => by
    cases o with
    | none => exact continuous_fst
    | some i => exact (continuous_apply i).comp continuous_snd

@[simp]
theorem piOptionEquivProdHomeomorph_apply {ι : Type*} (Y : Option ι → Type*)
    [∀ i, TopologicalSpace (Y i)] (f : ∀ i, Y i) :
    piOptionEquivProdHomeomorph Y f = (f none, fun i => f (some i)) :=
  (rfl)

end TauCeti
