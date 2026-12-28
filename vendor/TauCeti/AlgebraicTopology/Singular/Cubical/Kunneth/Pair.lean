/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Kunneth/Pair.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Excisive
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Prod
public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Relative

/-!
# The cubical Eilenberg–Zilber theorem for a product of pairs

For topological pairs `P = (X, A)` and `Q = (Y, B)`, the relative cubical chains of the product
pair `P × Q = (X × Y, A × Y ∪ X × B)` are the complex
`N(P × Q) = N(X × Y) ⧸ (N(A × Y) + N(X × B))` (`TopPair.cubicalChainComplexProd`, in
`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Prod`), which fits into the short
exact sequence

`0 ⟶ N(A × Y, A × B) ⟶ N(X × Y, X × B) ⟶ N(P × Q) ⟶ 0`

(`TopPair.shortExact_cubicalChainComplexProdShortComplex`).

The cubical cross product descends to the **cross product of pairs**
(`TauCeti.cubicalCrossProductPair`)

`N(X, A) ⊗ N(Y, B) ⟶ N(P × Q)`, `[a] ⊗ [b] ↦ [a × b]`.

It is the map on cokernels of a morphism from the short exact sequence obtained by tensoring
`N(A) ⟶ N(X) ⟶ N(X, A)` on the right with `N(Y, B)` to the sequence above, whose first two
components are the relative cross products of `A` and of `X` with `Q`. These are
quasi-isomorphisms by the relative Eilenberg–Zilber theorem for a space and a pair
(`TauCeti.quasiIso_cubicalCrossProductRel`), so by the five lemma the cross product of pairs is a
quasi-isomorphism (`TauCeti.quasiIso_cubicalCrossProductPair`): the **Eilenberg–Zilber theorem for
a product of pairs**. Consequently the Künneth map
`⨁_{p + q = n} Hₚ(X, A; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(N(P × Q))` is an isomorphism over a field
(`TauCeti.isIso_cubicalHomologyKunnethPair_of_isSemisimpleRing`), and over any commutative ring
when the relative homology of `P` is projective
(`TauCeti.isIso_cubicalHomologyKunnethPair_of_projective`). Everything is natural in both pairs.

No hypothesis is placed on the subspaces. When `A × Y` and `X × B` form an excisive couple, for
instance when `A` and `B` are open, the homology of `N(P × Q)` is the relative homology of
`(X × Y, A × Y ∪ X × B)`
(`TopPair.quasiIso_cubicalChainComplexProdComparison_of_isIso`, in
`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Excisive`). When `A` and `B` are
open, it is the relative singular homology of `(X × Y, A × Y ∪ X × B)`, and the Künneth map in
relative singular homology (`TauCeti.singularHomologyKunnethPair`, in
`TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Excisive`) is an isomorphism over a field
(`TauCeti.isIso_singularHomologyKunnethPair_of_isSemisimpleRing`) or when the relative homology
of `(X, A)` is projective (`TauCeti.isIso_singularHomologyKunnethPair_of_projective`). For compact
manifolds `M` and `N` with boundary, `(M, ∂M) × (N, ∂N)` is the pair `(M × N, ∂M × N ∪ M × ∂N)`,
and `N(P × Q)` is the complex in which cross products of fundamental chains rel boundary are
relative cycles.

On representatives the Künneth class is the class of the cross product: if the chains `a` and
`b` are relative cycles of `(X, A)` and `(Y, B)` representing `μ` and `ν`, then `a × b` is a
relative cycle of `(X × Y, A × Y ∪ X × B)` representing the Künneth class of `μ ⊗ ν`, read in the
relative homology of that pair through the comparison
`TopPair.cubicalChainComplexProdComparison` (`TopPair.IsCubicalRepresentative.crossProduct`).
This is how fundamental chains of products of manifolds with boundary are recognized as relative
cycles of the expected class.

## Main definitions

* `TauCeti.cubicalCrossProductPair k P Q`: the cross product `N(X, A) ⊗ N(Y, B) ⟶ N(P × Q)`.
* `TauCeti.cubicalCrossProductPairShortComplexMap k P Q`: the morphism of short exact sequences
  given by the relative cross products and the cross product of pairs.
* `TauCeti.cubicalHomologyKunnethPair k P Q n`: the Künneth map of a product of pairs.

## Main results

* `TauCeti.cubicalCrossProductPair_f_ιTensorObj_tmul`: the cross product of pairs sends
  `[a] ⊗ [b]` to `[a × b]`.
* `TauCeti.quasiIso_cubicalCrossProductPair`: the Eilenberg–Zilber theorem for a product of pairs.
* `TauCeti.cubicalCrossProductPair_naturality`, `TauCeti.cubicalHomologyKunnethPair_naturality`:
  naturality in both pairs.
* `TauCeti.isIso_cubicalHomologyKunnethPair`,
  `TauCeti.isIso_cubicalHomologyKunnethPair_of_isSemisimpleRing`,
  `TauCeti.isIso_cubicalHomologyKunnethPair_of_projective`: the Künneth theorem for a product of
  pairs.
* `TopPair.IsCubicalRepresentative.crossProduct`: the cross product of relative cycles
  representing `μ` and `ν` is a relative cycle of `(X × Y, A × Y ∪ X × B)` representing the
  Künneth class of `μ ⊗ ν`.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* A. Hatcher, *Algebraic Topology*, Section 3.B, the relative cross product
  `Hₚ(X, A) ⊗ H_q(Y, B) ⟶ Hₙ(X × Y, A × Y ∪ X × B)`.
* E. H. Spanier, *Algebraic Topology*, Chapter 5, Section 3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Limits

universe u

namespace TauCeti

variable (k : Type u) [CommRing k] (P Q : TopPair.{u})

/-- Tensoring on the right with `N(Y, B)` preserves the short exact sequence
`N(A) ⟶ N(X) ⟶ N(X, A)` of normalized cubical chains of a pair `(X, A)`, which splits in each
degree. -/
theorem shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex :
    (tensorRightShortComplex (Q.cubicalChainComplex k)
      (P.cubicalChainComplexShortComplex k)).ShortExact := by
  have (n : ℕ) : IsSplitMono (((normalizedCubicalChainComplex k).map P.map).f n) := by
    obtain ⟨r, hr⟩ := NormalizedCubicalChain.exists_comp_map_eq_id k P.isEmbedding_map.injective n
    exact .mk' ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩
  exact shortExact_tensorRightShortComplex _ _ (P.shortExact_cubicalChainComplexShortComplex k)

/-- The relative cross product of `X` with `Q` carries `N(A) ⊗ N(Y, B)` into the chains of
`X × Y` supported in `A × Y`, which vanish in the chains of the product pair. -/
private theorem cubicalCrossProductRel_cokernel_condition :
    (normalizedCubicalChainComplex k).map P.map ▷ Q.cubicalChainComplex k ≫
        cubicalCrossProductRel k P.fst Q ≫
          cokernel.π (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap (𝟙 Q) P.map)) =
      0 := by
  have h := cubicalCrossProductRel_naturality k P.snd Q P.map (𝟙 Q)
  rw [TopPair.cubicalChainComplexMap_id, tensorHom_id] at h
  rw [reassoc_of% h, cokernel.condition, Limits.comp_zero]

/-- **The cubical cross product of pairs** `N(X, A) ⊗ N(Y, B) ⟶ N(P × Q)` of `P = (X, A)` and
`Q = (Y, B)`, induced by the relative cross product `N(X) ⊗ N(Y, B) ⟶ N(X × Y, X × B)` on the
cokernels; it is characterized by `TauCeti.whiskerRight_π_cubicalCrossProductPair`. -/
def cubicalCrossProductPair :
    P.cubicalChainComplex k ⊗ Q.cubicalChainComplex k ⟶ P.cubicalChainComplexProd k Q :=
  have hS := shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex k P Q
  have := hS.epi_g
  hS.exact.gIsCokernel.desc
    (CokernelCofork.ofπ _ (cubicalCrossProductRel_cokernel_condition k P Q))

/-- The cross product of pairs is induced by the relative cross product: on `N(X) ⊗ N(Y, B)` it is
the relative cross product followed by the projection to the chains of the product pair. -/
@[reassoc (attr := simp)]
theorem whiskerRight_π_cubicalCrossProductPair :
    cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷ Q.cubicalChainComplex k ≫
        cubicalCrossProductPair k P Q =
      cubicalCrossProductRel k P.fst Q ≫
        cokernel.π (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap (𝟙 Q) P.map)) :=
  have hS := shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex k P Q
  have := hS.epi_g
  hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

/-- The cross product of pairs sends `[a] ⊗ [b]` to `[a × b]`, reindexed along `p + q = n`, for
normalized chains `a` of `X` and `b` of `Y`. -/
theorem cubicalCrossProductPair_f_ιTensorObj_tmul {p q n : ℕ} (h : p + q = n)
    (a : NormalizedCubicalChain P.fst k p) (b : NormalizedCubicalChain Q.fst k q) :
    (cubicalCrossProductPair k P Q).f n
        (ιTensorObj (P.cubicalChainComplex k) (Q.cubicalChainComplex k) p q n h
          ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f p a ⊗ₜ
            (cokernel.π ((normalizedCubicalChainComplex k).map Q.map)).f q b)) =
      (cokernel.π (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap (𝟙 Q) P.map))).f n
        ((cokernel.π ((normalizedCubicalChainComplex k).map (Q.prodLeft P.fst).map)).f n
          (NormalizedCubicalChain.cast k h
            (NormalizedCubicalChain.crossProduct P.fst Q.fst k p q a b))) := by
  have hι : (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷
      Q.cubicalChainComplex k).f n
        (ιTensorObj ((normalizedCubicalChainComplex k).obj P.fst) (Q.cubicalChainComplex k) p q n h
          (a ⊗ₜ (cokernel.π ((normalizedCubicalChainComplex k).map Q.map)).f q b)) =
      ιTensorObj (P.cubicalChainComplex k) (Q.cubicalChainComplex k) p q n h
        ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f p a ⊗ₜ
          (cokernel.π ((normalizedCubicalChainComplex k).map Q.map)).f q b) :=
    ConcreteCategory.congr_hom
      (ι_whiskerRight (cokernel.π ((normalizedCubicalChainComplex k).map P.map))
        (Q.cubicalChainComplex k) p q n h)
      (a ⊗ₜ (cokernel.π ((normalizedCubicalChainComplex k).map Q.map)).f q b)
  have hw := ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.f n) (whiskerRight_π_cubicalCrossProductPair k P Q))
    (ιTensorObj ((normalizedCubicalChainComplex k).obj P.fst) (Q.cubicalChainComplex k) p q n h
      (a ⊗ₜ (cokernel.π ((normalizedCubicalChainComplex k).map Q.map)).f q b))
  rw [comp_f, comp_f, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    cubicalCrossProductRel_f_ιTensorObj_tmul, hι] at hw
  exact hw

/-- **Naturality of the cross product of pairs** in both pairs. -/
@[reassoc]
theorem cubicalCrossProductPair_naturality {P' Q' : TopPair.{u}} (f : P ⟶ P') (g : Q ⟶ Q') :
    (TopPair.cubicalChainComplexMap k f ⊗ₘ TopPair.cubicalChainComplexMap k g) ≫
        cubicalCrossProductPair k P' Q' =
      cubicalCrossProductPair k P Q ≫ TopPair.cubicalChainComplexProdMap k P Q f g := by
  have hS := shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex k P Q
  have : Epi (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷
      Q.cubicalChainComplex k) := hS.epi_g
  refine (cancel_epi (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷
      Q.cubicalChainComplex k)).1 ?_
  have h₁ : cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷ Q.cubicalChainComplex k ≫
        (TopPair.cubicalChainComplexMap k f ⊗ₘ TopPair.cubicalChainComplexMap k g) =
      ((normalizedCubicalChainComplex k).map (TopPair.Hom.fst f) ⊗ₘ
        TopPair.cubicalChainComplexMap k g) ≫
          cokernel.π ((normalizedCubicalChainComplex k).map P'.map) ▷
            Q'.cubicalChainComplex k := by
    simp [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight]
  calc _ = ((normalizedCubicalChainComplex k).map (TopPair.Hom.fst f) ⊗ₘ
        TopPair.cubicalChainComplexMap k g) ≫ cubicalCrossProductRel k P'.fst Q' ≫
          cokernel.π (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap (𝟙 Q') P'.map)) := by
        rw [reassoc_of% h₁, whiskerRight_π_cubicalCrossProductPair]
    _ = cubicalCrossProductRel k P.fst Q ≫
          TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap g (TopPair.Hom.fst f)) ≫
            cokernel.π (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap (𝟙 Q') P'.map)) :=
        cubicalCrossProductRel_naturality_assoc _ _ _ _ _ _
    _ = cubicalCrossProductRel k P.fst Q ≫
          cokernel.π (TopPair.cubicalChainComplexMap k (TopPair.prodLeftMap (𝟙 Q) P.map)) ≫
            TopPair.cubicalChainComplexProdMap k P Q f g :=
        congrArg (cubicalCrossProductRel k P.fst Q ≫ ·)
          (TopPair.π_cubicalChainComplexProdMap k P Q f g).symm
    _ = _ := (whiskerRight_π_cubicalCrossProductPair_assoc k P Q _).symm

/-- **The Künneth map of a product of pairs**,
`⨁_{p + q = n} Hₚ(X, A; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(N(P × Q))`: the algebraic Künneth map of the
chain complexes `N(X, A)` and `N(Y, B)` followed by the map induced by the cross product of
pairs. -/
def cubicalHomologyKunnethPair (n : ℕ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (P.cubicalChainComplex k).homology p)
        (fun q ↦ (Q.cubicalChainComplex k).homology q) n ⟶
      (P.cubicalChainComplexProd k Q).homology n :=
  homologyKunneth (P.cubicalChainComplex k) (Q.cubicalChainComplex k) n ≫
    homologyMap (cubicalCrossProductPair k P Q) n

/-- The Künneth map of a product of pairs is the algebraic Künneth map followed by the map induced
by the cross product of pairs. -/
theorem cubicalHomologyKunnethPair_def (n : ℕ) :
    cubicalHomologyKunnethPair k P Q n =
      homologyKunneth (P.cubicalChainComplex k) (Q.cubicalChainComplex k) n ≫
        homologyMap (cubicalCrossProductPair k P Q) n :=
  (rfl)

/-- The Künneth map of a product of pairs restricts to the homology cross product followed by the
map induced by the cross product of pairs on each summand. -/
@[reassoc (attr := simp)]
theorem ι_cubicalHomologyKunnethPair (p q n : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (P.cubicalChainComplex k).homology p)
        (fun q ↦ (Q.cubicalChainComplex k).homology q) p q n h ≫
      cubicalHomologyKunnethPair k P Q n =
      homologyCross (P.cubicalChainComplex k) (Q.cubicalChainComplex k) p q n h ≫
        homologyMap (cubicalCrossProductPair k P Q) n := by
  rw [cubicalHomologyKunnethPair_def, ← Category.assoc, ι_homologyKunneth]

end TauCeti

namespace TopPair

open TauCeti

variable {k : Type u} [CommRing k] {P Q : TopPair.{u}}

/-- **The cross product of representatives represents the Künneth class.** If the chain `a` is a
relative cycle of `P = (X, A)` representing `μ ∈ Hₚ(X, A)` and `b` is one of `Q = (Y, B)`
representing `ν ∈ H_q(Y, B)`, then the cross product `a × b`, reindexed along `p + q = n`, is a
relative cycle of `(X × Y, A × Y ∪ X × B)`. Its class is the Künneth class of `μ ⊗ ν` in the
homology of `N(P × Q)`, read in the relative homology of `(X × Y, A × Y ∪ X × B)` through the
comparison map. -/
theorem IsCubicalRepresentative.crossProduct {p q n : ℕ} (h : p + q = n)
    {a : NormalizedCubicalChain P.fst k p} {μ : (P.cubicalChainComplex k).homology p}
    (ha : P.IsCubicalRepresentative k a μ)
    {b : NormalizedCubicalChain Q.fst k q} {ν : (Q.cubicalChainComplex k).homology q}
    (hb : Q.IsCubicalRepresentative k b ν) :
    (ofSubset (P.prodSubspace Q)).IsCubicalRepresentative k
      (NormalizedCubicalChain.cast k h (NormalizedCubicalChain.crossProduct P.fst Q.fst k p q a b))
      ((homologyMap (P.cubicalChainComplexProdComparison k Q) n).hom
        ((GradedObject.Monoidal.ιTensorObj _ _ p q n h ≫
          cubicalHomologyKunnethPair k P Q n).hom (μ ⊗ₜ ν))) := by
  obtain ⟨r, hr, rfl⟩ := (isCubicalRepresentative_iff a μ).1 ha
  obtain ⟨r', hr', rfl⟩ := (isCubicalRepresentative_iff b ν).1 hb
  refine (isCubicalRepresentative_iff _ _).2
    ⟨(cyclesMap (cubicalCrossProductPair k P Q ≫ P.cubicalChainComplexProdComparison k Q) n).hom
      ((cyclesCross (P.cubicalChainComplex k) (Q.cubicalChainComplex k) p q n h).hom (r ⊗ₜ r')),
      ?_, ?_⟩
  · -- The cycle `r ⊗ r'` is the tensor product of the relative chains of `a` and `b`.
    have hc : ((P.cubicalChainComplex k ⊗ Q.cubicalChainComplex k).iCycles n).hom
        ((cyclesCross (P.cubicalChainComplex k) (Q.cubicalChainComplex k) p q n h).hom
          (r ⊗ₜ r')) =
        (ιTensorObj (P.cubicalChainComplex k) (Q.cubicalChainComplex k) p q n h).hom
          ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f p a ⊗ₜ
            (cokernel.π ((normalizedCubicalChainComplex k).map Q.map)).f q b) := by
      rw [hr, hr']
      exact ConcreteCategory.congr_hom (cyclesCross_iCycles (P.cubicalChainComplex k)
        (Q.cubicalChainComplex k) p q n h) (r ⊗ₜ r')
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply, hc, comp_f,
      ConcreteCategory.comp_apply, cubicalCrossProductPair_f_ιTensorObj_tmul,
      ← ConcreteCategory.comp_apply, ← comp_f, π_cubicalChainComplexProdComparison]
    refine Eq.trans ?_ (π_cubicalChainComplexMap_f_apply k (P.prodLeftToProdSubspace Q) n _).symm
    rw [prodLeftToProdSubspace_fst]
    -- The comparison is induced by the identity of `X × Y`.
    exact congrArg _ (LinearMap.congr_fun (NormalizedCubicalChain.map_id k n) _).symm
  · rw [ι_cubicalHomologyKunnethPair, ModuleCat.hom_comp, LinearMap.comp_apply,
      ← LinearMap.comp_apply (homologyMap (P.cubicalChainComplexProdComparison k Q) n).hom,
      ← ModuleCat.hom_comp, ← homologyMap_comp, moduleCat_homologyMap_homologyCross_tmul]

end TopPair
