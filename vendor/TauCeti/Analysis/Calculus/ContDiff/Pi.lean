/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/Pi.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Products of `C^n` maps on finite products

A finite family of maps `f i : E i → F i`, each `C^n` on a set `s i`, assembles into the map
`Pi.map f : (∀ i, E i) → (∀ i, F i)`, `x ↦ (f i (x i))ᵢ`, which is `C^n` on the product set
`univ.pi s`. This is the finite-product analogue of `ContDiffOn.prodMap`; it shows that the
transition maps of product charts of finitely many manifolds are `C^n`.

## Main declarations

* `ContDiffOn.piMap`: a finite product of maps `C^n` on sets is `C^n` on the product set.
* `ContDiff.piSingle_apply`, `ContDiff.uncurry_piSingle_apply`: the family which is a `C^n` map
  `f` at one index and zero at the others is `C^n` at every index, and so is its uncurried form
  when `f` is a two-variable map with `C^n` uncurried form.
* `TauCeti.iteratedFDeriv_pi_apply`, `TauCeti.norm_iteratedFDeriv_pi_le`: the iterated derivatives
  of a map into a finite product are computed componentwise, and are bounded by a common bound on
  those of the components.

Replacing one coordinate by a function of the whole argument also preserves smoothness
(`ContDiff.update_self`). This extends the coordinate-replacement argument in
[KLS](https://github.com/human-ai-mathematics/kls-lean), commit
`65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/CoordinateChange.lean`.
-/

public section

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] {n : WithTop ℕ∞}

open scoped ContDiff

/-- Replacing one coordinate of the argument by a `C^r` function preserves `C^r` regularity. -/
theorem ContDiff.update_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]
    {r : ℕ∞ω} (i : ι) {w : (∀ j, E j) → E i} (hw : ContDiff 𝕜 r w) :
    ContDiff 𝕜 r (fun x ↦ Function.update x i (w x)) := by
  refine contDiff_pi.2 fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · simpa using hw
  · simpa [Function.update_apply, hji] using contDiff_apply (𝕜 := 𝕜) (F' := E) j

namespace TauCeti

variable {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace 𝕜 (F i)] {f : ∀ i, G → F i} {x : G} {n : ℕ}

end TauCeti
