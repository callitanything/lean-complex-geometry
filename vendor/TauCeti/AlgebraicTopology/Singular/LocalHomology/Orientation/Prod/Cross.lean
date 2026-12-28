/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/LocalHomology/Orientation/Prod/Cross.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

/-!
# The local cross product of oriented local orientations

The local cross product (`TauCeti.localHomologyCross`) and the ordered product of orientations
(`Orientation.prod`, listing a basis of the first factor before one of the second) give two
products of local orientations. They differ by the Koszul sign of the dimensions.

* **Vector spaces.** For real normed spaces `E` and `F` of dimensions `m + 1` and `n + 1` and local
  orientations `z` of `E` and `z'` of `F` at the origin, the local cross product of `z` and `z'`,
  read in the local homology of `E × F` at the origin, is `(-1) ^ ((m + 1) (n + 1))` times their
  ordered product `TauCeti.LocalOrientation.prod`, the local orientation selected by the product
  of the orientations selecting `z` and `z'`
  (`TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`). On the
  Euclidean models this is the cross product of the standard generators computed through cubes
  (`singularHomologyMap_euclideanULiftAppendEquiv_singularHomologyKunnethPair_stdULiftGenerator`);
  every other case is transported along continuous linear equivalences, under which the local
  cross product is natural (`TauCeti.localHomologyCross_comp_localHomologyMap`).
* **Oriented charts.** For charts `φ` of `M` at `x` and `ψ` of `N` at `y`, with values in real
  inner product spaces oriented by `ν` and `ν'`, the local cross product of the local orientations
  they select is `(-1) ^ ((m + 1) (n + 1))` times the local orientation selected by the product
  orientation of `ν` and `ν'` in the product chart
  (`TauCeti.localHomologyCross_localOrientationOfOrientedChart`). The two sides are compared
  after pulling back to the product of the chart sources and pushing forward along the centred
  charts, where the oriented-chart local orientations become the local orientations of the models
  (`OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart`).

The chart statement is the local input for comparing the homological orientation of a product of
smooth oriented manifolds with the product of their homological orientations.

## Main results

* `TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`: the local cross
  product of local orientations of vector spaces is the Koszul sign times their ordered product.
* `TauCeti.localHomologyCross_localOrientationOfOrientedChart`: the same comparison for the local
  orientations selected by oriented charts.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set TopPair

namespace TauCeti

section Model

/-- The product pair `(ℝᵃ⁺¹, ℝᵃ⁺¹ ∖ {0}) × (ℝᵇ⁺¹, ℝᵇ⁺¹ ∖ {0})`, restricted to the origin and
carried by the concatenation of coordinates, is the map of pairs given by the concatenation. -/
private theorem prodPairIso_hom_comp_euclideanULiftAppendEquiv (a b : ℕ) :
    (prodPairIso ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1)))))
        ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin (b + 1)))))).hom ≫
      TopPair.ofSubsetMap (𝟙 (TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1))) ×
          EuclideanSpace ℝ (ULift.{0} (Fin (b + 1))))))
        (compl_subset_compl.2 singleton_prod_singleton.ge) ≫
      (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1)).complZeroPairIso.hom =
      TopPair.ofSubsetMap (X := TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1)))) ⊗
            TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (b + 1)))))
          (TopCat.ofHom (X := ↑(TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1)))) ⊗
            TopCat.of (EuclideanSpace ℝ (ULift.{0} (Fin (b + 1))))))
            (ContinuousMap.ofClass (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1))))
          (euclideanULiftAppendEquiv_mapsTo (a + 1) (b + 1)) :=
  TopPair.hom_ext_of_fst _ (by
    rw [ContinuousLinearEquiv.complZeroPairIso_hom]
    -- `erw`: the maps of pairs are typed on `TopCat.of` spaces and on the tensor product of
    -- `TopCat`, which agree only after unfolding `TopPair.ofSubset`.
    erw [Hom.fst_comp, Hom.fst_comp, prodPairIso_hom_fst, ofSubsetMap_fst, ofSubsetMap_fst,
      ofSubsetMap_fst]
    rfl)

/-- The cross product of the standard local orientations of `ℝᵃ⁺¹` and `ℝᵇ⁺¹` is
`(-1) ^ ((a + 1) (b + 1))` times their ordered product. -/
private theorem localHomologyCross_stdULiftOrientation (a b : ℕ) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin (a + 1))) ×
          EuclideanSpace ℝ (ULift.{0} (Fin (b + 1))))) ⊆ {0} ×ˢ {0}) (a + 1 + (b + 1))
        (localHomologyCross {0} {0} (a + 1) (b + 1)
          (((stdULiftOrientation.{0} a).localOrientation
              (finrank_euclideanSpace_ulift_fin (a + 1))).val ⊗ₜ
            ((stdULiftOrientation.{0} b).localOrientation
              (finrank_euclideanSpace_ulift_fin (b + 1))).val)) =
      (-1 : ℤ) ^ ((a + 1) * (b + 1)) •
        (LocalOrientation.prod (finrank_euclideanSpace_ulift_fin (a + 1))
          (finrank_euclideanSpace_ulift_fin (b + 1)) rfl
          ((stdULiftOrientation.{0} a).localOrientation (finrank_euclideanSpace_ulift_fin (a + 1)))
          ((stdULiftOrientation.{0} b).localOrientation
            (finrank_euclideanSpace_ulift_fin (b + 1)))).val := by
  -- Compare both sides after the isomorphism `A` induced by the concatenation of coordinates,
  -- read with coefficients `ℤ`.
  apply (TopPair.singularHomologyMapIso (ModuleCat.of ℤ (ULift.{0} ℤ))
      (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1)).complZeroPairIso
      (a + 1 + (b + 1)) ≪≫ uliftIntSingularHomologyIso _ _).toLinearEquiv.injective
  simp only [Iso.toLinearEquiv_apply, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
    ConcreteCategory.comp_apply, map_zsmul]
  -- The right side: `A` carries the ordered product of the standard orientations to the
  -- standard orientation.
  have hR : TopPair.singularHomologyMap
      (euclideanULiftAppendEquiv.{0} (a + 1) (b + 1)).complZeroPairIso.hom
      (ModuleCat.of ℤ (ULift.{0} ℤ))
        (a + 1 + (b + 1))
        (LocalOrientation.prod (finrank_euclideanSpace_ulift_fin (a + 1))
          (finrank_euclideanSpace_ulift_fin (b + 1)) rfl
          ((stdULiftOrientation.{0} a).localOrientation (finrank_euclideanSpace_ulift_fin (a + 1)))
          ((stdULiftOrientation.{0} b).localOrientation
            (finrank_euclideanSpace_ulift_fin (b + 1)))).val =
      ((stdULiftOrientation.{0} (a + 1 + b)).localOrientation
        (finrank_euclideanSpace_ulift_fin (a + 1 + b + 1))).val := by
    rw [LocalOrientation.prod_localOrientation, ← LocalOrientation.coe_map,
      ← Orientation.localOrientation_map, finCongr_refl, Orientation.reindex_refl,
      Equiv.refl_apply]
    exact congrArg (fun ω ↦ (Orientation.localOrientation ω _).val)
      (map_euclideanULiftAppendEquiv_prod_stdULiftOrientation a b)
  rw [hR]
  -- `erw`: the degree is `a + 1 + (b + 1)` here and `a + 1 + b + 1` in the lemma, equal by `rfl`.
  erw [Orientation.uliftIntSingularHomologyIso_hom_localOrientation (n := a + 1 + b)]
  -- The left side: read the cross product with coefficients `ℤ` as the Künneth class of the
  -- standard generators, and the restriction followed by `A` as the concatenation of coordinates.
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp_assoc,
    singularHomologyMap_comp_uliftIntSingularHomologyIso_hom,
    localHomologyCross_comp_uliftIntSingularHomologyIso_hom_assoc]
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  rw [Orientation.uliftIntSingularHomologyIso_hom_localOrientation,
    Orientation.uliftIntSingularHomologyIso_hom_localOrientation, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp, prodPairIso_hom_comp_euclideanULiftAppendEquiv]
  have hc :=
    singularHomologyMap_euclideanULiftAppendEquiv_singularHomologyKunnethPair_stdULiftGenerator
      ℤ a b
  simp only [ConcreteCategory.comp_apply] at hc
  exact hc.trans (int_smul_eq_zsmul _ _ _)

end Model

section Linear

variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {m n : ℕ}

/-- Transporting the factors of a local cross product at the origin along continuous linear
equivalences `f` and `g` transports the cross product along `f × g`. -/
private theorem localHomologyRestriction_localHomologyCross_map (f : E ≃L[ℝ] E')
    (g : F ≃L[ℝ] F') {p q : ℕ} (z : LocalOrientation E 0 p) (z' : LocalOrientation F 0 q) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (E' × F')) ⊆ {0} ×ˢ {0})
        (p + q) (localHomologyCross {0} {0} p q
          ((z.map f.complZeroPairIso).val ⊗ₜ (z'.map g.complZeroPairIso).val)) =
      TopPair.singularHomologyMap (f.prodCongr g).complZeroPairIso.hom
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + q)
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (E × F)) ⊆ {0} ×ˢ {0})
          (p + q) (localHomologyCross {0} {0} p q (z.val ⊗ₜ z'.val))) := by
  have hfg : (ContinuousMap.ofClass (f : E →L[ℝ] E')).prodMap
      (ContinuousMap.ofClass (g : F →L[ℝ] F')) ⁻¹' ({0} : Set (E' × F')) ⊆
      {((0 : E), (0 : F))} := fun x hx ↦
    Prod.ext (f.map_eq_zero_iff.1 (congrArg Prod.fst (mem_singleton_iff.1 hx)))
      (g.map_eq_zero_iff.1 (congrArg Prod.snd (mem_singleton_iff.1 hx)))
  rw [LocalOrientation.coe_map, LocalOrientation.coe_map,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  refine (localHomologyRestriction_localHomologyCross_localHomologyMap_tmul
    (ContinuousMap.ofClass (f : E →L[ℝ] E')) (ContinuousMap.ofClass (g : F →L[ℝ] F')) _ _
    (singleton_prod_singleton.ge : ({0} : Set (E' × F')) ⊆ {0} ×ˢ {0}) hfg z.val z'.val).trans ?_
  -- Both sides map along `f × g` from the local homology at the origin `(0, 0) = 0`.
  rfl

/-- **The local cross product of local orientations of vector spaces.** For real normed spaces `E`
and `F` of dimensions `m + 1` and `n + 1`, the local cross product of local orientations `z` of
`E` and `z'` of `F` at the origin, read in the local homology of `E × F` at the origin, is
`(-1) ^ ((m + 1) (n + 1))` times their ordered product `z × z'`
(`TauCeti.LocalOrientation.prod`), the local orientation selected by the product of the
orientations selecting `z` and `z'`. -/
theorem localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod
    (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1) (z : LocalOrientation E 0 (m + 1))
    (z' : LocalOrientation F 0 (n + 1)) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (E × F)) ⊆ {0} ×ˢ {0})
        (m + 1 + (n + 1)) (localHomologyCross {0} {0} (m + 1) (n + 1) (z.val ⊗ₜ z'.val)) =
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) • (z.prod hE hF rfl z').val := by
  -- On the Euclidean models every local orientation is a sign times the standard one.
  have hmodel (z₀ : LocalOrientation (EuclideanSpace ℝ (ULift.{0} (Fin (m + 1)))) 0 (m + 1))
      (z₀' : LocalOrientation (EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) 0 (n + 1)) :
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (EuclideanSpace ℝ (ULift.{0} (Fin (m + 1))) ×
          EuclideanSpace ℝ (ULift.{0} (Fin (n + 1))))) ⊆ {0} ×ˢ {0}) (m + 1 + (n + 1))
          (localHomologyCross {0} {0} (m + 1) (n + 1) (z₀.val ⊗ₜ z₀'.val)) =
        (-1 : ℤ) ^ ((m + 1) * (n + 1)) •
          (z₀.prod (finrank_euclideanSpace_ulift_fin (m + 1))
            (finrank_euclideanSpace_ulift_fin (n + 1)) rfl z₀').val := by
    rcases LocalOrientation.eq_or_eq_neg
        (singularHomologyComplZeroIso (finrank_euclideanSpace_ulift_fin (m + 1))) z₀
        ((stdULiftOrientation.{0} m).localOrientation (finrank_euclideanSpace_ulift_fin (m + 1)))
      with rfl | rfl <;>
    rcases LocalOrientation.eq_or_eq_neg
        (singularHomologyComplZeroIso (finrank_euclideanSpace_ulift_fin (n + 1))) z₀'
        ((stdULiftOrientation.{0} n).localOrientation (finrank_euclideanSpace_ulift_fin (n + 1)))
      with rfl | rfl <;>
    simp only [LocalOrientation.prod_neg_left, LocalOrientation.prod_neg_right,
      LocalOrientation.coe_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, zsmul_neg,
      neg_neg, localHomologyCross_stdULiftOrientation]
  -- Transport `z` and `z'` from the Euclidean models.
  have := FiniteDimensional.of_finrank_eq_succ hE
  have := FiniteDimensional.of_finrank_eq_succ hF
  set L₁ := ContinuousLinearEquiv.ofFinrankEq
    (hE.trans (finrank_euclideanSpace_ulift_fin.{0} (m + 1)).symm)
  set L₂ := ContinuousLinearEquiv.ofFinrankEq
    (hF.trans (finrank_euclideanSpace_ulift_fin.{0} (n + 1)).symm)
  rw [← LocalOrientation.map_map_symm z L₁.complZeroPairIso,
    ← LocalOrientation.map_map_symm z' L₂.complZeroPairIso,
    ← ContinuousLinearEquiv.complZeroPairIso_symm, ← ContinuousLinearEquiv.complZeroPairIso_symm,
    localHomologyRestriction_localHomologyCross_map, hmodel, map_zsmul,
    ← LocalOrientation.coe_map,
    ← LocalOrientation.prod_map_complZeroPairIso (finrank_euclideanSpace_ulift_fin (m + 1))
      (finrank_euclideanSpace_ulift_fin (n + 1)) hE hF]

end Linear


section Chart

variable {M N X Y Z : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {m n : ℕ}

end Chart

end TauCeti
