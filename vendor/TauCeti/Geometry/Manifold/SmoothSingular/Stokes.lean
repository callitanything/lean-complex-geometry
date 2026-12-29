/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/SmoothSingular/Stokes.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
public import TauCeti.Analysis.Calculus.DifferentialForm.Simplex
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Stokes' theorem for smooth singular simplices and chains

Let `σ` be a smooth singular `(p + 1)`-simplex of a `C²` manifold `M` (possibly with boundary or
corners) and `φ` a `C¹` `p`-form on `M` with values in a real normed space `F`. Then

`∫_σ dφ = ∑_{i = 0}^{p + 1} (-1)ⁱ ∫_{δᵢ σ} φ`,

where `δᵢ σ` is the `i`-th face of `σ` in the simplicial set of smooth singular simplices
(`TauCeti.SmoothSimplex.integral_mextDeriv`, and
`TauCeti.SmoothSimplex.integral_mextDeriv_of_contMDiffAt` when `φ` is only `C¹` along the image of
`σ`). Summing over the simplices of a chain, integration of
forms turns the boundary of smooth singular chains into the exterior derivative: the integration
cochain of `φ`, precomposed with the differential of the smooth singular chain complex, is the
integration cochain of `dφ` (`TauCeti.d_comp_integrationCochain`). Consequently, the integration
cochain of a closed form is a cocycle (`TauCeti.d_comp_integrationCochain_eq_zero`), and an exact
form integrates to zero over every smooth singular cycle
(`TauCeti.integrationCochain_mextDeriv_apply_eq_zero`).

The proof pulls `φ` back to the standard simplex `Δᵖ⁺¹ ⊆ ℝᵖ⁺¹` along `σ.extension`, with
derivatives taken within `Δᵖ⁺¹`. Since `Δᵖ⁺¹` has unique derivatives
(`TauCeti.uniqueDiffOn_fullSimplex`) and is the closure of its interior
(`TauCeti.closure_interior_fullSimplex`), pullback within `Δᵖ⁺¹` commutes with exterior
differentiation (`TauCeti.extDerivWithin_mpullbackWithin`), reducing the identity to Euclidean
simplex Stokes (`ContDiffOn.integral_extDerivWithin_fullSimplex`) and the face-pullback formula
`TauCeti.SmoothSimplex.integral_δ`.

In degree `0`, the fundamental theorem of calculus for smooth `1`-simplices holds on any charted
space without manifold smoothness hypotheses (`TauCeti.SmoothSimplex.integral_mextDeriv_ofFunction`,
fixing the face sign convention `δ₀ σ` = endpoint, `δ₁ σ` = initial point), and for general `C¹`
`0`-forms on any `C¹` manifold (`TauCeti.SmoothSimplex.integral_mextDeriv_eq_sub`).

## Main results

* `TauCeti.SmoothSimplex.integral_mextDeriv_of_contMDiffAt`,
  `TauCeti.SmoothSimplex.integral_mextDeriv`,
  `TauCeti.SmoothSimplex.integral_mextDerivₗ`: Stokes' theorem for smooth singular simplices.
* `TauCeti.SmoothSimplex.sum_integral_δ_eq_zero_of_mextDeriv_eq_zero_on`,
  `TauCeti.SmoothSimplex.sum_integral_δ_eq_zero_of_mextDeriv_eq_zero`,
  `TauCeti.SmoothSimplex.sum_integral_δ_eq_zero_of_mem_closedForms`: closed forms integrate to zero
  over the boundary of a smooth `(p + 1)`-simplex.
* `TauCeti.SmoothSimplex.integral_mextDeriv_ofFunction_of_contMDiffAt`,
  `TauCeti.SmoothSimplex.integral_mextDeriv_ofFunction`,
  `TauCeti.SmoothSimplex.integral_mextDeriv_eq_sub`,
  `TauCeti.SmoothSimplex.integral_eq_zero_of_mem_exactForms_of_eq`: degree-`0` fundamental theorem
  of calculus on smooth `1`-simplices.
* `TauCeti.d_comp_integrationCochain`, `TauCeti.integrationCochain_d_apply`: Stokes' theorem for
  smooth singular chains, as an identity of cochains and evaluated on a chain.
* `TauCeti.d_comp_integrationCochain_eq_zero`: the integration cochain of a closed form is a
  cocycle.
* `TauCeti.integrationCochain_mextDeriv_apply_eq_zero`: an exact form integrates to zero over
  every smooth singular cycle.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, Theorem 18.12 (Stokes's
  theorem for chains).
-/

public section

noncomputable section

open Bundle CategoryTheory MeasureTheory Set Simplicial Opposite
open scoped Manifold ContDiff

universe u

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

namespace SmoothSimplex

section Stokes

variable [IsManifold I 2 M]

/-- **Stokes' theorem for smooth singular simplices** (pointwise `C¹` hypothesis). For a smooth
singular `(p + 1)`-simplex `σ` of a `C²` manifold `M` and a `p`-form `φ` with values in a real
normed space `F` that is `C¹` at each point of the image of `σ`, the integral of `dφ` over `σ` is
the alternating sum of the integrals of `φ` over the faces of `σ`. -/
theorem integral_mextDeriv_of_contMDiffAt (σ : SmoothSimplex I M (p + 1))
    {φ : RoughForm I M F p}
    (hφ : ∀ x : fullSimplex (p + 1), ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] F) y (φ y)) (σ.toContinuousMap x)) :
    σ.integral (mextDeriv φ) =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) •
        integral ((smoothSingularSubcomplex I M : SSet).δ i σ) φ := by
  have hpull : ContDiffOn ℝ
      (F := EuclideanSpace ℝ (Fin (p + 1)) [⋀^Fin p]→L[ℝ] F) 1
      (mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1))) I σ.extension (fullSimplex (p + 1)) φ)
      (fullSimplex (p + 1)) :=
    σ.contDiffOn_mpullbackWithin_of_contMDiffAt (n := 1) hφ σ.extension_coe
  have hext : ∀ x ∈ fullSimplex (p + 1),
      mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1))) I σ.extension
        (fullSimplex (p + 1)) (mextDeriv φ) x =
      extDerivWithin
        (mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1))) I σ.extension
          (fullSimplex (p + 1)) φ)
        (fullSimplex (p + 1)) x := by
    intro x hx
    have hφx : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin p]→L[ℝ] F))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin p]→L[ℝ] F) y (φ y)) (σ.extension x) := by
      rw [σ.extension_coe ⟨x, hx⟩]
      exact (hφ ⟨x, hx⟩).mdifferentiableAt one_ne_zero
    exact (extDerivWithin_mpullbackWithin
      ((σ.contMDiffOn_extension x hx).of_le (by simp))
      (uniqueDiffOn_fullSimplex (p + 1))
      (by rw [closure_interior_fullSimplex]; exact hx) hx hφx).symm
  refine (integral_def σ (mextDeriv φ)).trans ?_
  refine (setIntegral_congr_fun (isClosed_fullSimplex (p + 1)).measurableSet
    fun x hx ↦ congrArg (fun η ↦ η fun i ↦ EuclideanSpace.single i 1) (hext x hx)).trans ?_
  refine hpull.integral_extDerivWithin_fullSimplex.trans
    (Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : ℝ) ^ (i : ℕ) • ·) (σ.integral_δ i φ).symm)

/-- **Stokes' theorem for a smooth singular simplex.** The integral of the exterior derivative of
a `C¹` form over a smooth singular `(p + 1)`-simplex is the alternating sum of the integrals of the
form over the faces of the simplex. -/
theorem integral_mextDeriv (σ : SmoothSimplex I M (p + 1))
    {φ : RoughForm I M F p} (hφ : IsSmoothForm I 1 φ) :
    σ.integral (mextDeriv φ) =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) •
        integral ((smoothSingularSubcomplex I M : SSet).δ i σ) φ :=
  σ.integral_mextDeriv_of_contMDiffAt
    fun x ↦ (isSmoothForm_def _ _).mp hφ (σ.toContinuousMap x)

end Stokes

section DegreeZero

variable [CompleteSpace F]

end DegreeZero

end SmoothSimplex

section Cochain

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type} [Ring R] [Module R F]

/-- **Stokes' theorem for smooth singular chains.** Integrating a `C¹` form over the boundary of a
smooth singular chain with coefficients in `R` is integrating its exterior derivative over the
chain: the integration cochain of `φ`, precomposed with the differential of the smooth singular
chain complex, is the integration cochain of `dφ`. -/
@[reassoc]
theorem d_comp_integrationCochain {φ : RoughForm I M F p} (hφ : IsSmoothForm I 1 φ) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).d (p + 1) p ≫
      integrationCochain φ = integrationCochain (mextDeriv φ) := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_smul]
  rw [integrationCochain_ιChainComplex, one_smul, SmoothSimplex.integral_mextDeriv σ hφ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, map_zsmul, integrationCochain_ιChainComplex, one_smul,
    ← Int.cast_smul_eq_zsmul ℝ]
  simp

/-- The integration cochain of a closed `C¹` form is a cocycle. -/
theorem d_comp_integrationCochain_eq_zero {φ : RoughForm I M F p} (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).d (p + 1) p ≫
      integrationCochain φ = 0 := by
  rw [d_comp_integrationCochain hφ, hdφ, integrationCochain_zero]

end Cochain

end TauCeti
