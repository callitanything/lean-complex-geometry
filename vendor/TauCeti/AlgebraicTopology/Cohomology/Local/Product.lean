/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/Local/Product.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Local.Cross
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Local cohomology of a product at a point

Let `V₁` and `V₂` be finite-dimensional real normed spaces of dimensions `p` and `q`, and `K` a
commutative ring. The local cohomology groups `Hᵖ(V₁, V₁ ∖ {0}; K)`, `H^q(V₂, V₂ ∖ {0}; K)` and
`Hᵖ⁺^q(V₁ × V₂, (V₁ × V₂) ∖ {0}; K)` are copies of `K`. This file proves that the product
`pr₁^* g₁ ⌣ pr₂^* g₂` (`TauCeti.complZeroPairCross`) of generators `g₁` and `g₂` is a generator
(`TauCeti.span_complZeroPairCross_eq_top`), for every commutative ring `K`, and the same for
topological vector spaces linearly homeomorphic to `V₁` and `V₂`, such as the fibres of vector
bundles (`TauCeti.span_complZeroPairCross_eq_top_of_continuousLinearEquiv`). On the fibres of a
direct sum of vector bundles this says that the product of two Thom classes is a Thom class
(`TauCeti.IsThomClass.thomPairCup`).

The proof compares relative with absolute classes on compact spaces.

* At points `x₁ ∈ M₁` and `x₂ ∈ M₂` with charts, a class of local cohomology generates exactly
  when its Kronecker pairing with a generator of local homology is a unit
  (`TauCeti.span_singularCohomology_complSingleton_eq_top_iff`). Suppose that some absolute
  classes `μ₁ ∈ Hₚ(M₁; K)` and `μ₂ ∈ H_q(M₂; K)` map to generators of the local homology at `x₁`
  and `x₂`, as fundamental classes of closed manifolds do. The image of the cross product
  `μ₁ × μ₂` in the local homology of `M₁ × M₂` at `(x₁, x₂)` pairs with `pr₁^* a₁ ⌣ pr₂^* a₂` to
  `⟨a₁, μ₁⟩ ⟨a₂, μ₂⟩`
  (`TopCat.singularKronecker_singularRelativeCupPullback_fst_snd_singularHomologyCross`), a unit
  when `a₁` and `a₂` generate. A linear form on a copy of `K` which takes a unit value at a class
  forces that class to generate, so the product generates
  (`TauCeti.span_singularRelativeCupPullback_fst_snd_eq_top`).
* A space `V` of dimension `p ≥ 1` is an open subset of its one-point compactification, the sphere
  `Sᵖ` (`onePointEquivSphereOfFinrankEq`), whose standard generator of `Hₚ(Sᵖ; K)` is a
  fundamental class (`TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator`); in
  dimension `0` the space is a point. Local cohomology is unchanged along open embeddings into
  Hausdorff spaces, by excision for the compact set `{x}`
  (`TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_singleton`), and the product of the
  open embeddings `V₁ → M₁` and `V₂ → M₂` carries the product of classes on `M₁ × M₂` to the
  product on `V₁ × V₂` (`TauCeti.complZeroPairCross_singularCohomologyMap_ofSubsetMap`).

## Main results

* `TauCeti.span_singularRelativeCupPullback_fst_snd_eq_top`: at points carrying local fundamental
  classes, the product of generators of local cohomology is a generator.
* `TauCeti.exists_isOpenEmbedding_span_singularHomologyπ_eq_top`: a finite-dimensional real
  normed space embeds openly into a Hausdorff space with an absolute homology class mapping to a
  generator of the local homology at the image of `0`.
* `TauCeti.span_complZeroPairCross_eq_top`: the product of generators of the local cohomology of
  `V₁` and `V₂` at the origin is a generator.
* `TauCeti.span_complZeroPairCross_eq_top_of_continuousLinearEquiv`: the same for topological
  vector spaces linearly homeomorphic to `V₁` and `V₂`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10, the cross product of fibre generators in the product formula for
  Thom classes.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (cross products and the Kronecker pairing) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set Topology

universe w

namespace TauCeti

variable {K : Type w} [CommRing K]

section Points

variable {M₁ M₂ : Type w} [TopologicalSpace M₁] [T1Space M₁] [TopologicalSpace M₂] [T1Space M₂]
  {E₁ E₂ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

end Points

section VectorSpace

/-- A finite-dimensional real normed space `V` embeds openly into a Hausdorff space with a class of
homology in degree `dim V` mapping to a generator of the local homology at the image of `0`: the
space `V` itself, a point, in dimension `0`, and otherwise its one-point compactification, the
sphere of dimension `dim V`, with its fundamental class. -/
theorem exists_isOpenEmbedding_span_singularHomologyπ_eq_top (V : Type w)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (M : Type w) (_ : TopologicalSpace M) (_ : T2Space M) (e : C(V, M)), IsOpenEmbedding e ∧
      ∃ μ, Submodule.span K {((TopPair.ofSubset ({e 0}ᶜ : Set (TopCat.of M))).singularHomologyπ
        (ModuleCat.of K K) (finrank ℝ V) μ)} = ⊤ := by
  rcases eq_or_ne (finrank ℝ V) 0 with h | h
  · -- In dimension `0` the map to relative homology is onto in degree `0`.
    refine ⟨V, inferInstance, inferInstance, ContinuousMap.id V, .id, ?_⟩
    obtain ⟨z, hz⟩ := exists_span_singularHomology_complSingleton_eq_top (k := K)
      (OpenPartialHomeomorph.refl V) (mem_univ (0 : V)) rfl
    have : Epi ((TopPair.ofSubset ({(0 : V)}ᶜ : Set (TopCat.of V))).singularHomologyπ
        (ModuleCat.of K K) (finrank ℝ V)) := by
      rw [h]
      infer_instance
    obtain ⟨μ, hμ⟩ := (ModuleCat.epi_iff_surjective _).1 this z
    exact ⟨μ, hμ.symm ▸ hz⟩
  · -- Otherwise `V` is the complement of a point in its one-point compactification, a sphere.
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero h
    let s := onePointEquivSphereOfFinrankEq (V := V) (ι := Fin (d + 1 + 1)) (by simp [hd])
    let e : C(V, TopCat.sphere.{w} (d + 1)) :=
      ⟨Homeomorph.ulift.symm ∘ s ∘ (↑), Homeomorph.ulift.symm.continuous.comp
        (s.continuous.comp OnePoint.continuous_coe)⟩
    refine ⟨TopCat.sphere.{w} (d + 1), inferInstance, inferInstance, e,
      Homeomorph.ulift.symm.isOpenEmbedding.comp
        (s.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe), ?_⟩
    rw [hd]
    refine ⟨singularHomologyTopCatSphereGenerator K d, ?_⟩
    -- The map to local homology is the map to the homology of the pair `(Sᵈ⁺¹, Sᵈ⁺¹ ∖ {e 0})`.
    exact (singularHomologyToLocalHomology_eq_singularHomologyπ (ModuleCat.of K K) (e 0)
      (singularHomologyTopCatSphereGenerator K d)) ▸
        (isFundamentalClass_iff _).1 (isFundamentalClass_singularHomologyTopCatSphereGenerator K d)
          (e 0)

variable {V₁ V₂ : Type w} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]

end VectorSpace

end TauCeti
