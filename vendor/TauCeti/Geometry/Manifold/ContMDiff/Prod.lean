/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth maps from products

Mathlib equips a product of model vector spaces both with the product of their self-models and
with the self-model of the product. This file provides the `C^n` bridge between those
definitionally distinct presentations.

These bridges are useful when transporting `C^n` and `C^n`-on-a-set statements between product
chart coordinates and the self-model of the product model space.

The file also records a tube lemma: a map from a product which is `C^n` at every point of a
compact slice `{x} × K` is `C^n` on a product of open neighbourhoods of `x` and of `K`. For a family
`f : N → M → M` of self-maps, read as the map `(p, x) ↦ f p x` from `N × M`, joint smoothness along
a slice `{p₀} × M` passes to the iterates `p ↦ (f p)^[k]`, since the orbits of `f p₀` stay in that
slice.

## Main results

* `contMDiff_prod_modelWithCornersSelf_iff`: a map from a product of model vector spaces is `C^n`
  for the product of the self-models if and only if it is `C^n` for the self-model of the product.
* `contMDiffOn_prod_modelWithCornersSelf_iff`, `contMDiffAt_prod_modelWithCornersSelf_iff`: the
  same bridge for `C^n` maps on a set and at a point.
* `ContMDiffAt.contMDiffAt_prod_fst_slice`, `ContMDiffAt.contMDiffAt_prod_snd_slice`: fixing
  one of the last two factors of a three-factor product preserves joint regularity.
* `ContMDiffAt.differentiableAt_slice_fst`: a jointly differentiable family is differentiable
  in its scalar variable at a fixed manifold parameter.
* `ContMDiffAt.mdifferentiableAt_slice_right`, `ContMDiffAt.mdifferentiableAt_slice_left`: a
  jointly `C^n` family of maps, `n ≠ 0`, has differentiable slices in each variable.
* `TauCeti.contMDiff_prod_prod_modelWithCornersSelf_iff`,
  `TauCeti.contMDiffOn_prod_prod_modelWithCornersSelf_iff`,
  `TauCeti.contMDiffAt_prod_prod_modelWithCornersSelf_iff`: the same bridge on the left factor of
  a product `(E₁ × E₂) × N₃` with an arbitrary manifold `N₃`.
* `TauCeti.exists_isOpen_prod_contMDiffOn`: the tube lemma for maps from a product which are
  `C^n` along a compact slice.
* `TauCeti.contMDiffAt_uncurry_iterate`: the iterates of a family of self-maps which is jointly
  `C^n` along a slice `{p₀} × M` are jointly `C^n` along it.
* `TauCeti.contMDiffAt_uncurry_of_eventually_const_off`: joint regularity along a slice extends
  off a closed set where nearby members of the family are constant.
* `TauCeti.eventually_mdifferentiableAt_slice`: a jointly `C¹` family along a compact slice
  has differentiable slices uniformly on that compact set for all nearby parameters.
* `TauCeti.eventually_mdifferentiableAt_family`: a family `Φ : P → M → N` which is jointly `C^n`,
  `n ≠ 0`, at `(p₀, x)` has `Φ p` differentiable at `x` for all `p` near `p₀`.
* `TauCeti.eventually_mdifferentiableAt_mem_extChartAt_source`: a family `F : E₁ → E₂ → M` which
  is jointly `C^n`, `n ≠ 0`, at `z₀`, with `F z₀.1 z₀.2` in an extended chart source, has
  differentiable slices `F z.1` at `z.2` with values in that source for all `z` near `z₀`.
* `TauCeti.eventually_eventually_mdifferentiableAt_mem_extChartAt_source`: the curried form of
  the previous statement, for `x` near `z₀.1` and then `y` near `z₀.2`.
* `TauCeti.contMDiff_prodMap_id_prodMap_equivRealProdCLM_symm`: reading the complex factor of
  `P × ℂ × V` in real coordinates is `C^n` from the self-model of `P × (ℝ × ℝ) × V`.
* `TauCeti.contMDiff_prodMk_equivRealProdCLM_symm`: the same on `(P × (ℝ × ℝ)) × M` for a
  manifold `M`, with the factors regrouped as `P × (ℂ × M)`.
* `TauCeti.contMDiff_uncurry_const_mul_comp_const_mul`: `(t, x) ↦ ε * H (ε * t) x` is `C^n`
  when `H` is.

-/

public section

open Set Filter
open scoped ContDiff Manifold Topology

variable {𝕜 E₁ E₂ E' H' M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H' M]
  {n : WithTop ℕ∞} {f : E₁ × E₂ → M} {s : Set (E₁ × E₂)}

/-- A map from a product of model vector spaces is `C^n` on a set for the product of the
self-models if and only if it is `C^n` on that set for the self-model of the product. -/
theorem contMDiffOn_prod_modelWithCornersSelf_iff :
    ContMDiffOn (𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)) I' n f s ↔
      ContMDiffOn 𝓘(𝕜, E₁ × E₂) I' n f s := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

section Slices

variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]

end Slices

namespace TauCeti

section NestedProd

variable {E₃ H₃ N₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [TopologicalSpace H₃]
  {J₃ : ModelWithCorners 𝕜 E₃ H₃} [TopologicalSpace N₃] [ChartedSpace H₃ N₃]
  {g : (E₁ × E₂) × N₃ → M} {t : Set ((E₁ × E₂) × N₃)}

end NestedProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H' (X × Y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

section RealCoords

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end RealCoords

end TauCeti
