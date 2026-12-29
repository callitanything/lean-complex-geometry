/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/Local/Linear.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Linear coordinate changes on local cohomology

An invertible real linear map acts on `Hⁿ(E, E ∖ {0}; R, N)` by the sign of its
determinant. Here the chain coefficient module `R` is projective, while the cochain
coefficient module `N` is arbitrary. The formula holds in every degree, including
for a zero-dimensional space.

In particular, orientation-preserving linear changes of coordinates fix every local
cohomology class, whereas orientation-reversing ones negate it. So two continuous linear
isomorphisms `f f' : V ≃ E` pull a class of `Hⁿ(E, E ∖ {0})` back to classes that differ by the
sign of the determinant of `f⁻¹ ≫ f'`
(`ContinuousLinearEquiv.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`). This is
the transition formula needed to compare the local fibre generators of an oriented Thom class. In
odd dimension the antipodal map `x ↦ -x` therefore acts by `-1`
(`TauCeti.singularCohomologyMap_neg_complZeroPairIso_hom`).

Read through a continuous linear equivalence `f : V ≃L[ℝ] E`, a class of `Hᵈ(V, V ∖ {0}; K)`
generates it exactly when its Kronecker pairing with the image under `f⁻¹` of a generator of
`H_d(E, E ∖ {0}; K)` is a unit
(`ContinuousLinearEquiv.span_singularCohomology_compl_zero_eq_top_iff`).

The proof uses the determinant action on local homology in
`TauCeti.singularHomologyMap_continuousLinearMap_compl_zero` and the relative
Kronecker equivalence in `TauCeti.singularCohomologyComplSingletonKroneckerEquiv`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Section 10 (oriented fibre
  generators of Thom classes).
* A. Hatcher, *Algebraic Topology*, Sections 3.1 and 3.3 (universal coefficients and
  local orientations).
-/

public noncomputable section

open CategoryTheory Module

universe w

namespace TauCeti

variable {k : Type*} [CommRing k] (R N : ModuleCat.{w} k) [Module.Projective k R]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An invertible real linear map acts on local cohomology at zero by the sign of its
determinant, with arbitrary cochain coefficients and projective chain coefficients. -/
theorem singularCohomologyMap_continuousLinearMap_compl_zero (f : E →L[ℝ] E)
    (hf : Set.MapsTo f ({0}ᶜ : Set E) {0}ᶜ) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
        (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.ofClass f)) hf) n =
      (SignType.sign f.det : ℤ) • 𝟙 _ := by
  have hx : (0 : E) ∈ (OpenPartialHomeomorph.refl E).source := by simp
  apply ModuleCat.hom_ext
  ext α
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_id,
    LinearMap.id_apply]
  apply (singularCohomologyComplSingletonKroneckerEquiv R N
    (OpenPartialHomeomorph.refl E) hx n).injective
  rw [singularCohomologyComplSingletonKroneckerEquiv_apply,
    singularCohomologyComplSingletonKroneckerEquiv_apply]
  rw [TopPair.singularKronecker_naturality,
    singularHomologyMap_continuousLinearMap_compl_zero]
  simp

/-- **The antipodal map acts by `-1` in odd dimension.** For `E` of odd finite dimension, `x ↦ -x`
acts as `-1` on `Hᵈ(E, E ∖ {0}; R, N)` in every degree `d`, by the sign of
`det (-1) = (-1) ^ finrank E = -1`. -/
@[simp]
theorem singularCohomologyMap_neg_complZeroPairIso_hom (d : ℕ) (hodd : Odd (finrank ℝ E)) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).complZeroPairIso.hom d = -𝟙 _ := by
  have hdet : ((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E).det = -1 := by
    have hneg : (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (-1 : ℝ) • LinearMap.id := by
      ext; simp
    rw [ContinuousLinearMap.det, hneg, LinearMap.det_smul, LinearMap.det_id, mul_one,
      hodd.neg_one_pow]
  have hf : Set.MapsTo ((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E) ({0}ᶜ : Set E)
      {0}ᶜ :=
    (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).mapsTo_compl_zero
  have hneg : (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).complZeroPairIso.hom =
      TopPair.ofSubsetMap
        (TopCat.ofHom
            (ContinuousMap.ofClass (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E)))) hf :=
    ContinuousLinearEquiv.complZeroPairIso_hom _
  -- The determinant-sign action.
  have hact : TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      (TopPair.ofSubsetMap
        (TopCat.ofHom
            (ContinuousMap.ofClass (((ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) : E →L[ℝ] E)))) hf)
      d = -𝟙 _ := by
    refine (singularCohomologyMap_continuousLinearMap_compl_zero R N _ hf d).trans ?_
    simp [hdet]
  rw [hneg, hact]

end TauCeti
