/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/LocalHomology/Noncompact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicTopology.Singular.CompactSupport
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Ring.ULift
import Mathlib.Geometry.Manifold.HasGroupoid
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.MayerVietoris
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Topology.Compactness.Compact

/-!
# Vanishing of top singular homology on noncompact manifolds

Let `M` be a Hausdorff space modelled on a real normed space `E` of finite dimension `n`, that is,
a topological `n`-manifold without boundary, and let `N` be a module over a ring `Λ`. Combining
compact supports (Hatcher, Proposition 3.33) with local homology vanishing on compact sets
(Hatcher, Lemma 3.27(b)), this file proves:

* `Hₖ(M; N) = 0` for every `k > n`, with no compactness or connectedness assumption on `M`
  (`TauCeti.isZero_singularHomology_of_lt`), extending
  `TauCeti.isZero_singularHomology_of_compactSpace` by removing compactness;
* Hatcher's Proposition 3.29: `Hₖ(M; N) = 0` for every `k ≥ n` whenever no connected component of
  `M` is compact (`TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent`),
  and in particular when `M` is preconnected and noncompact
  (`TauCeti.isZero_singularHomology_of_noncompactSpace`).

Contrapositively, if `M` is preconnected and `Hₖ(M; N)` is nonzero (or nontrivial) in some degree
`k ≥ n`, then `M` is compact (`TauCeti.compactSpace_of_not_isZero_singularHomology` and
`TauCeti.compactSpace_of_nontrivial_singularHomology`). In
`TauCeti.Geometry.Manifold.PoincareConjecture`, this forces compactness of any Hausdorff
`n`-manifold without boundary homotopy equivalent to `Sⁿ`, since for `n ≥ 1` such a manifold is
connected with nontrivial top integral homology `Hₙ(M; ℤ) ≅ ℤ`. Likewise every proper open
subset of a preconnected `n`-manifold has vanishing homology in degrees `k ≥ n`
(`TauCeti.isZero_singularHomology_of_isOpen_ne_univ`).

## Main results

* `TauCeti.eq_zero_of_forall_isCompact_singularHomologyπ_eq_zero`: in a weakly locally compact
  Hausdorff space whose compact subsets have vanishing local homology in degree `k + 1`, a class in
  `Hₖ(M; N)` vanishing in `Hₖ(M, M ∖ L; N)` for all compact `L` is zero.
* `TauCeti.isZero_singularHomology_of_forall_isCompact_isZero_localHomology`: in a weakly locally
  compact Hausdorff space whose local homology along compact sets vanishes above degree `n`,
  `Hₖ(M; N) = 0` for `k > n`; this covers manifolds with boundary or corners.
* `TauCeti.isZero_singularHomology_of_lt`: `Hₖ(M; N) = 0` for `k > n` on every Hausdorff
  `n`-manifold without boundary.
* `TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent`: `Hₖ(M; N) = 0` for
  `k ≥ n` when no connected component of `M` is compact.
* `TauCeti.isZero_singularHomology_of_noncompactSpace`: Hatcher's Proposition 3.29, `Hₖ(M; N) = 0`
  for `k ≥ n` on a preconnected noncompact Hausdorff `n`-manifold without boundary.
* `TauCeti.compactSpace_of_not_isZero_singularHomology` and
  `TauCeti.compactSpace_of_nontrivial_singularHomology`: nonvanishing or nontriviality of
  `Hₖ(M; N)` for some `k ≥ n` on a preconnected Hausdorff `n`-manifold forces `CompactSpace M`.
* `TauCeti.isZero_singularHomology_of_isOpen_ne_univ`: for preconnected `M` and proper open
  `U ⊂ M`, `Hₖ(U; N) = 0` for `k ≥ n`.
* `ModuleCat.finrank_singularHomology_eq_zero_of_lt`,
  `ModuleCat.finrank_singularHomology_eq_zero_of_forall_not_isCompact_connectedComponent`, and
  `ModuleCat.finrank_singularHomology_eq_zero_of_noncompactSpace`: the corresponding rank-vanishing
  statements.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Lemma 3.27(b) (p. 236), Proposition 3.29 (p. 239), and Proposition 3.33 (p. 244).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set TopCat Topology

universe w

namespace TauCeti

/-
Proof outline for `SameUniverse` and `General`:

Every class `z ∈ Hₖ(M; N)` comes from an open subset `U` contained in a compact subset `K` of `M`
(`TauCeti.exists_isOpen_isCompact_singularHomologyMap_subtypeVal_eq`). Suppose `z` maps to zero in
the local homology `Hₖ(M, M ∖ K; N)`. By exactness of the pair `(M, M ∖ K)`, `z` also comes from a
class `v ∈ Hₖ(M ∖ K; N)`. For `k ≥ n`, the compact set `K ∖ U` satisfies
`Hₖ₊₁(M, M ∖ (K ∖ U); N) = 0` (`TauCeti.isZero_localHomology_of_isCompact`), so the inclusion of
`(K ∖ U)ᶜ = U ∪ (M ∖ K)` into `M` induces a monomorphism `Hₖ(U ∪ (M ∖ K); N) ⟶ Hₖ(M; N)`. The
classes on the disjoint open subsets `U` and `M ∖ K` therefore agree in `Hₖ(U ∪ (M ∖ K); N)`, hence
both vanish (`TauCeti.eq_zero_and_eq_zero_of_singularHomologyMap_inclusion_eq_of_disjoint`), so
`z = 0`.

When `k > n`, the local homology `Hₖ(M, M ∖ K; N)` vanishes unconditionally. When `k = n` and no
connected component of `M` is compact, for each `x ∈ K` the connected component of `x` is closed,
hence cannot lie inside `K`, so it meets `M ∖ K` at a point `x₀`. Since `M` is locally path
connected, `x₀` and `x` lie in the same path component. Because `U ⊆ K ⊆ M ∖ {x₀}`, the local class
of `z` vanishes at `x₀`, hence at `x` by transport along a path (`TauCeti.localHomologySystemCone`),
and therefore `z` maps to zero in `Hₙ(M, M ∖ K; N)`
(`TauCeti.eq_zero_of_forall_localHomologyRestriction_eq_zero`).

Finally, `ChartedSpace.ofFinrankEq` replaces an arbitrary finite-dimensional model space `E` by
`ULift.{w} (Fin n) → ℝ` in the universe `w` of `M`, and restriction of scalars along
`ULift.{w} ℤ →+* Λ` (`CategoryTheory.Functor.isZero_singularHomologyFunctor_iff`) unties the
coefficient ring universe from `w`.
-/

section TopologicalSpace

variable {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ) {M : Type w} [TopologicalSpace M]

/-- **Compact-exhaustion vanishing criterion.** In a weakly locally compact Hausdorff space `M`
where `Hₖ₊₁(M, M ∖ D; N) = 0` for every compact `D ⊆ M`, a class `α ∈ Hₖ(M; N)` whose image in
`Hₖ(M, M ∖ L; N)` vanishes for every compact `L ⊆ M` is zero. -/
theorem eq_zero_of_forall_isCompact_singularHomologyπ_eq_zero
    [T2Space M] [WeaklyLocallyCompactSpace M] {k : ℕ}
    (hhigh : ∀ D : Set M, IsCompact D → IsZero (localHomology N D (k + 1)))
    (α : ((toSSet.obj (of M)).homology N k : ModuleCat.{w} Λ))
    (hπ : ∀ L : Set M, IsCompact L →
      (TopPair.ofSubset (Lᶜ : Set (of M))).singularHomologyπ (C := ModuleCat.{w} Λ) N k α = 0) :
    α = 0 := by
  obtain ⟨K, hK, αK, hαK⟩ := exists_isCompact_singularHomologyMap_subtypeVal_eq (Y := M) N k α
  -- `((singularHomologyFunctor _ k).obj N).obj X` and `.map f` are definitionally
  -- `(toSSet.obj X).homology N k` and `SSet.homologyMap (toSSet.map f) N k`.
  change ((toSSet.obj (of K)).homology N k : ModuleCat.{w} Λ) at αK
  change SSet.homologyMap (toSSet.map (ofHom (ContinuousMap.subtypeVal K))) N k αK = α at hαK
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have hDc : IsCompact (L \ interior L) := hL.inter_right isOpen_interior.isClosed_compl
  have hUVD : interior L ∪ Lᶜ = (L \ interior L)ᶜ := by
    rw [Set.sdiff_eq, compl_inter, compl_compl, union_comm]
  obtain ⟨β, hβ⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (Lᶜ : Set (of M))).singularHomology_exact_space N k) α (hπ L hL)
  refine eq_zero_of_disjoint_isOpen_of_isZero_localHomology N isOpen_interior
    hL.isClosed.isOpen_compl
    (disjoint_left.2 fun _ hxU hxLc ↦ hxLc (interior_subset hxU)) hUVD (hhigh _ hDc)
    ⟨SSet.homologyMap (toSSet.map (ofHom (ContinuousMap.inclusion hKL))) N k αK, ?_⟩
    ⟨β, hβ⟩
  rw [← hαK, ← ConcreteCategory.comp_apply, ← SSet.homologyMap_comp, ← toSSet.map_comp,
    TopCat.ofHom_inclusion_comp_ofHom_subtypeVal]

/-- **Homology vanishes above the local dimension** (Hatcher, Lemma 3.27(b) and
Proposition 3.33). In a weakly locally compact Hausdorff space `M` whose local homology along
compact sets vanishes above degree `n`, the singular homology `Hₖ(M; N)` vanishes for `k > n`. -/
theorem isZero_singularHomology_of_forall_isCompact_isZero_localHomology
    [T2Space M] [WeaklyLocallyCompactSpace M] {n : ℕ}
    (h : ∀ K : Set M, IsCompact K → ∀ k, n < k → IsZero (localHomology N K k)) {k : ℕ}
    (hk : n < k) : IsZero ((toSSet.obj (of M)).homology N k) := by
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun α ↦ ?_)
  exact eq_zero_of_forall_isCompact_singularHomologyπ_eq_zero N
    (fun D hD ↦ h D hD (k + 1) (by lia)) α
    fun L hL ↦ (ModuleCat.subsingleton_of_isZero (h L hL k hk)).elim _ _

end TopologicalSpace

section SameUniverse

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ) {n : ℕ}
  {M E : Type w} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

private lemma isZero_singularHomology_of_lt_aux (hn : finrank ℝ E = n) {k : ℕ} (hk : n < k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj (of M)) := by
  have := ChartedSpace.locallyCompactSpace E M
  exact isZero_singularHomology_of_forall_isCompact_isZero_localHomology N
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact N hn hK hk) hk

end SameUniverse

section General

variable {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ) {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **The singular homology of a manifold vanishes above the dimension** (Hatcher, Lemma 3.27(b)
and Proposition 3.33). For any Hausdorff space `M` modelled on a real normed space of dimension
`n`, `Hₖ(M; N) = 0` for `k > n`, without assuming compactness or connectedness. -/
theorem isZero_singularHomology_of_lt (hn : finrank ℝ E = n) {k : ℕ} (hk : n < k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj (of M)) := by
  let _ : ChartedSpace (ULift.{w} (Fin n) → ℝ) M :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (by simp [hn])
  let φ : ULift.{w} ℤ →+* Λ := (Int.castRingHom Λ).comp ULift.ringEquiv.toRingHom
  exact ((ModuleCat.restrictScalars.{w} φ).isZero_singularHomologyFunctor_iff N k (of M)).1
    (isZero_singularHomology_of_lt_aux (E := ULift.{w} (Fin n) → ℝ) _ (by simp) hk)

end General

end TauCeti

namespace ModuleCat

open AlgebraicTopology TauCeti

variable {Λ : Type*} [Ring Λ] [Nontrivial Λ] (N : ModuleCat.{w} Λ) {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

end ModuleCat
