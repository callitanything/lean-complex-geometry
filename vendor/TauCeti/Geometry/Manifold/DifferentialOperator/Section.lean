/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialOperator/Section.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support.Local
public import TauCeti.Geometry.Manifold.VectorBundle.Section.VanishingIdeal
public import TauCeti.RingTheory.Derivation.DifferentialOperator
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Differential operators between sections of vector bundles

Let `V` and `W` be real vector bundles over a finite-dimensional Hausdorff smooth manifold `M`.
The smooth sections `Γ(V)` and `Γ(W)` are modules over `C^∞(M)`, so Grothendieck's algebraic
notion of a differential operator of order `r` (`TauCeti.differentialOperators`) applies to real
linear maps `P : Γ(V) → Γ(W)`. This file reads that notion pointwise through the ideals `I_x` of
smooth functions vanishing at `x`.

A differential operator of order `r` sends `I_x ^ (r + 1) Γ(V)` into `I_x Γ(W)`. A section that
vanishes near `x` lies in every `I_x ^ (r + 1) Γ(V)`, and a section in `I_x Γ(W)` vanishes at `x`,
so differential operators are local. For a finite-rank smooth bundle `W` the sections vanishing at
`x` are exactly `I_x Γ(W)`, and the algebraic criterion
`TauCeti.mem_differentialOperators_iff_forall_apply_mem_smul_top` shows that `P` has order `r`
exactly when `(P s) x = 0` for every `x` and every `s ∈ I_x ^ (r + 1) Γ(V)`. Neither fact needs
compactness, any assumption on `V`, or any assumption on the boundary of `M`.

Peetre's theorem (`TauCeti.Geometry.Manifold.DifferentialOperator.Peetre.Section`) supplies the
converse to locality: on a compact manifold every local operator has finite order.

The operators of order `0` are the maps linear over the smooth functions. Every smooth bundle map,
a family of fibrewise linear maps `ϕ x : V x → W x` whose map of total spaces is smooth, acts on
sections by `s ↦ (x ↦ ϕ x (s x))` (`ContMDiffSection.mapLinearMap`) as an operator of order `0`;
this holds for `C^n` bundle maps acting on `C^n` sections over any nontrivially normed field.
Conversely, when `V` has finite rank, every operator of order `0` is of this form: it is pointwise,
with fibre maps `TauCeti.smoothSectionFiberMap`, and this family of fibre maps is smooth because it
sends smooth sections to smooth sections (`TauCeti.Manifold.contMDiff_hom_iff`). This is the tensor
characterization lemma, the algebraic description of bundle homomorphisms used for the zeroth-order
terms of differential operators.

## Main results

* `TauCeti.differentialOperators_section_apply_eq_zero_of_eventuallyEq`: differential operators
  between sections are local.
* `TauCeti.tsupport_differentialOperators_section_apply_subset`: differential operators do not
  enlarge the closed supports of sections, since local maps do not
  (`TauCeti.tsupport_apply_subset_of_local`). Composites and sums of local
  operators are local (`TauCeti.apply_eq_zero_of_local_comp`, `TauCeti.apply_eq_zero_of_local_add`).
* `TauCeti.tsupport_smulCommutator_section_apply_subset`: commutators with multiplication by
  smooth functions preserve the property of not enlarging supports.
* `TauCeti.mem_differentialOperators_section_iff_forall_apply_eq_zero`: a linear map between
  sections has order `r` exactly when it kills `I_x ^ (r + 1) Γ(V)` at every point `x`.
* `TauCeti.mem_differentialOperators_section_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero`:
  an operator whose value at each point only depends on the derivatives of order at most `m` of
  sections read in a chart and a frame has order `m`.
* `TauCeti.mapLinearMap_mem_differentialOperators_zero`: `C^n` bundle maps act on `C^n` sections
  as operators of order `0`.
* `TauCeti.mem_differentialOperators_zero_iff_exists_eq_mapLinearMap`: for `V` of finite rank, the
  operators of order `0` are exactly the actions of smooth bundle maps, whose fibre maps are
  unique (`ContMDiffSection.mapLinearMap_inj`).

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §19 (linear differential operators between vector bundles).
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

/-! ### Bundle maps -/

section BundleMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W]

end BundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle F'' U] [VectorBundle ℝ F'' U]

/-- **Differential operators between sections are local.** If `P : Γ(V) → Γ(W)` is a differential
operator of order `r` in Grothendieck's sense and `s` vanishes near `x`, then `(P s) x = 0`. -/
theorem differentialOperators_section_apply_eq_zero_of_eventuallyEq
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {r : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ r)
    {s : Cₛ^∞⟮I; F, V⟯} {x : M} (hs : ∀ᶠ y in 𝓝 x, s y = 0) : P s x = 0 :=
  apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top (apply_mem_smul_top_of_mem_pow_smul_top hP _
    (mem_smoothVanishingIdeal_pow_smul_top_of_eventuallyEq_zero hs (r + 1)))

/-! ### Operators of order zero -/

end TauCeti

namespace TauCeti

/-! ### Operators depending on jets in charts and frames -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]

end TauCeti
