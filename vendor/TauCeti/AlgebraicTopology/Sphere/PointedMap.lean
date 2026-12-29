/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Sphere/PointedMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Algebra.Group.ZMultiples

/-!
# Pointed maps out of a sphere are classified by homology

Let `X` be an `(n + 1)`-connected space. Pointed maps `(Sⁿ⁺², N) → (X, x)` out of the sphere,
pointed at its north pole `N`, are the generalized loops of `X` (`GenLoop.sphereEquiv`), and their
pointed homotopy classes form `πₙ₊₂(X, x)` (`HomotopyGroup.sphereEquiv`). The Hurewicz class of
such a map is the image of the fundamental class of the sphere, and the Hurewicz map is injective
on `πₙ₊₂(X, x)` by the Hurewicz theorem. So two pointed maps inducing the same map on
`Hₙ₊₂(-; ℤ)` are homotopic relative to the north pole
(`ContinuousMap.homotopicRel_of_singularHomologyMap_eq`). Without any connectivity hypothesis, a
map `Sⁿ → Y`, `n ≥ 1`, is null-homotopic as soon as the homotopy group `πₙ(Y, y)` at the image of
the north pole is trivial (`ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup`).

For `X = Sⁿ⁺²` this is the pointed form of Hopf's theorem for self-maps of a sphere of dimension at
least two: the homotopy class of a pointed self-map is determined by its degree. In particular a
pointed self-map `δ` of degree `±1`, that is, one inducing a surjection on `Hₙ₊₂(Sⁿ⁺²; ℤ) ≅ ℤ`,
satisfies `δ ∘ δ ≃ id` relative to the north pole: the induced map on `ℤ` is multiplication by
`±1`, so its square is the identity. Since the sphere is homogeneous
(`TauCeti.Sphere.exists_homeomorph_apply_eq`), conjugating by a homeomorphism extends this to
self-maps fixing any point `y`, with `δ ∘ δ ≃ id` relative to `y`
(`ContinuousMap.homotopicRel_comp_self_id_of_surjective_singularHomologyMap`). Barraud, Damian,
Humilière and Oancea use this to retract the double loop space of a sphere off that of a manifold
in the proof of their Lemma 7.6.

## Main results

* `ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup`: a map out of `Sⁿ` is
  null-homotopic when `πₙ` vanishes at the image of the north pole.
* `ContinuousMap.homotopicRel_of_singularHomologyMap_eq`: pointed maps from `Sⁿ⁺²` to an
  `(n + 1)`-connected space are homotopic relative to the north pole when they agree on
  `Hₙ₊₂(-; ℤ)`.
* `ContinuousMap.homotopicRel_comp_self_id_of_surjective_singularHomologyMap`: a pointed self-map
  of `Sⁿ⁺²` of degree `±1`, at any base point, squares to the identity up to pointed homotopy.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.2, Theorem 4.32 and Corollary 4.25.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, proof of Lemma 7.6.
-/

public section

open CategoryTheory AlgebraicTopology Metric TauCeti
open scoped Topology.Homotopy

namespace ContinuousMap

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

/-- **Pointed maps out of a sphere are classified by homology.** If `πₖ(X, x)` is trivial for every
`k < n + 2`, two pointed maps `(Sⁿ⁺², N) → (X, x)` that induce the same map on `Hₙ₊₂(-; ℤ)` are
homotopic relative to the north pole `N`. -/
theorem homotopicRel_of_singularHomologyMap_eq
    {f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, X)}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hf : f (sphereNorthPole (n + 2)) = x) (hg : g (sphereNorthPole (n + 2)) = x)
    (h : singularHomologyMap ℤ (n + 2) f = singularHomologyMap ℤ (n + 2) g) :
    f.HomotopicRel g {sphereNorthPole (n + 2)} := by
  -- Read `f` and `g` as generalized loops of `X`.
  let e := GenLoop.sphereEquiv (n + 2) X x
  have hp : GenLoop.toSphere (e.symm ⟨f, hf⟩) = f :=
    (GenLoop.coe_sphereEquiv_apply _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have hq : GenLoop.toSphere (e.symm ⟨g, hg⟩) = g :=
    (GenLoop.coe_sphereEquiv_apply _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  -- Their Hurewicz classes are the images of that of the tautological loop of the sphere, so they
  -- agree, and the Hurewicz map is injective on `πₙ₊₂(X, x)`.
  have hpq : (⟦e.symm ⟨f, hf⟩⟧ : HomotopyGroup (Fin (n + 2)) X x) = ⟦e.symm ⟨g, hg⟩⟧ := by
    refine (HomotopyGroup.bijective_hurewicz hX).1 ?_
    simp only [HomotopyGroup.hurewicz_mk]
    rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp _ (e.symm ⟨f, hf⟩),
      GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp _ (e.symm ⟨g, hg⟩), hp, hq,
      ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    -- `singularHomologyMap ℤ (n + 2) f` is by definition the underlying linear map of the morphism
    -- that the singular homology functor assigns to `f`.
    exact LinearMap.congr_fun h _
  simpa only [hp, hq] using GenLoop.homotopic_iff_toSphere.1 (Quotient.exact hpq)

end ContinuousMap
