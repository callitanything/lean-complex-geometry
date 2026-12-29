/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialOperator/PrincipalSymbol/Section.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.VanishingIdeal
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The principal symbol of a differential operator between vector bundles

Let `V` and `W` be smooth real vector bundles over a finite-dimensional Hausdorff manifold `M`,
with `V` of finite rank, and let `P : Γ(V) → Γ(W)` be a differential operator of order at most
`m` between their smooth sections, in Grothendieck's sense of iterated commutators with
multiplication operators (`TauCeti.differentialOperators`); no continuity of `P` is assumed.
With `[P, f] = P ∘ M_f - M_f ∘ P`, the `m`-fold commutator `[⋯[P, f₁], …, fₘ]` is linear over the
smooth functions, so its value `([⋯[P, f₁], …, fₘ] s)(x)` depends only on `s(x)`
(`TauCeti.smoothSectionFiberMap`). At an interior point `x` it also depends only on the
differentials `(df₁)ₓ, …, (dfₘ)ₓ`, and is real-multilinear and symmetric in them. This gives the
**commutator symbol** of `P` at `x`,

`TauCeti.sectionCommutatorSymbol I hx P : T_x*M × ⋯ × T_x*M → Hom(V_x, W_x)`,
`(df₁(x), …, dfₘ(x)) ↦ (s(x) ↦ ([⋯[P, f₁], …, fₘ] s)(x))`
(`TauCeti.sectionCommutatorSymbol_mvfderiv`),

and the **principal symbol** of `P` at `x`, in the geometric convention without factors of `i`,

`TauCeti.sectionPrincipalSymbol I hx P ξ = (1 / m!) σ(ξ, …, ξ) : V_x → W_x`,

so that `σ_geom(P)(df_x) s(x) = (1 / m!) ([⋯[P, f], …, f] s)(x)` with `m` copies of `f`
(`TauCeti.sectionPrincipalSymbol_mvfderiv`). This is the vector bundle version of
`TauCeti.smoothPrincipalSymbol`, which treats operators on the smooth functions. In the Fourier
convention of pseudodifferential operators, where `∂ⱼ` has symbol `i ξⱼ`, the principal symbol of
an operator of order `m` is `i ^ m` times this one.

The principal symbol is homogeneous of degree `m` in the covector, vanishes on operators of lower
order, and is multiplicative: `σ(P ∘ Q) = σ(P) ∘ σ(Q)` when the intermediate bundle `W` is also
smooth and of finite rank, which the comparison with the cotangent symbol of `I_x` likewise
needs. On a boundaryless manifold, the commutator symbol of an operator of order at most `m + 1`
vanishes identically exactly when the operator has order at most `m`, and by polarization so does
its principal symbol. An operator of order zero is a `C^∞(M)`-linear map, and its principal
symbol is its fibre map.

The principal symbol of the commutator `⁅P, Q⁆ = P ∘ Q - Q ∘ P` of operators on `Γ(V)` of orders
at most `m` and `k` is the commutator of their principal symbols. Unlike the scalar symbols of
operators on functions, these are endomorphisms of the fibres of `V` and need not commute. On a
boundaryless manifold and for `1 ≤ m + k`, `⁅P, Q⁆` has order at most `m + k - 1` exactly when they
commute at every covector.

## Main definitions

* `TauCeti.sectionCommutatorSymbol I hx`: the commutator symbol at an interior point `x`, a real
  multilinear map on the cotangent space `T_x*M` with values in `Hom(V_x, W_x)`, linear in the
  operator.
* `TauCeti.sectionPrincipalSymbol I hx P`: the principal symbol of `P` at `x`, a homogeneous
  function of degree `m` on `T_x*M` with values in `Hom(V_x, W_x)`.
* `TauCeti.sectionPrincipalSymbolₗ I hx P`: for `P` of order at most one, the principal symbol at
  `x` as a linear map on `T_x*M`.

## Main results

* `TauCeti.sectionCommutatorSymbol_mvfderiv`, `TauCeti.sectionPrincipalSymbol_mvfderiv`: the values
  at differentials of functions are the iterated commutators.
* `TauCeti.sectionCommutatorSymbol_mvfderiv_of_forall_apply_eq_zero`: for functions `fᵢ` vanishing
  at `x`, the commutator symbol at their differentials is `s(x) ↦ (P (f₁ ⋯ fₘ • s))(x)`.
* `TauCeti.exists_mvfderiv_eq_and_apply_eq`: covectors and fibre vectors at `x` are the
  differentials of smooth functions vanishing at `x` and the value of a smooth section.
* `TauCeti.eq_sectionCommutatorSymbol_iff`: the commutator symbol is the multilinear map with
  these values.
* `TauCeti.sectionCommutatorSymbol_comp_perm`: the commutator symbol is symmetric.
  For an operator of order at most two this reads `[[P, ξ], η] = [[P, η], ξ]`
  (`TauCeti.sectionCommutatorSymbol_comm`).
* `TauCeti.compMultilinearMap_sectionCommutatorSymbol_eq_of_apply_const`: by polarization, the
  commutator symbol is the symmetric multilinear map equal to `m!` times the principal symbol on
  the diagonal.
* `TauCeti.smoothSectionFiberEquiv_cotangentSymbol`: comparison with the cotangent symbol of the
  vanishing ideal, through `I_x / I_x² ≃ T_x*M` and `Γ(V) / I_x Γ(V) ≃ V_x`.
* `TauCeti.sectionPrincipalSymbol_smul_covector`: the principal symbol is homogeneous of degree
  `m`; for `m = 1` it is moreover additive (`TauCeti.sectionPrincipalSymbol_add_covector`).
* `TauCeti.sectionCommutatorSymbol_eq_zero_of_mem_differentialOperators`,
  `TauCeti.sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators`: an operator of order at
  most `m`, viewed as one of order at most `m + 1`, has vanishing commutator and principal
  symbols.
* `TauCeti.forall_sectionCommutatorSymbol_eq_zero_iff`: on a boundaryless manifold, an operator of
  order at most `m + 1` has vanishing commutator symbol at every point exactly when it has order
  at most `m`.
* `TauCeti.forall_sectionPrincipalSymbol_eq_zero_iff`: on a boundaryless manifold, an operator of
  order at most `m + 1` has vanishing principal symbol at every point exactly when it has order at
  most `m`.
* `TauCeti.sectionPrincipalSymbol_mk_smul`: multiplying the values of an operator by a smooth
  function `g` multiplies its principal symbol at `x` by `g(x)`.
* `TauCeti.sectionPrincipalSymbol_mvfderiv_of_order_one`: a first-order operator has
  `σ_geom(P)(df_x) s(x) = P(f s)(x) - f(x) (P s)(x)`.
* `TauCeti.sectionCommutatorSymbol_mvfderiv_pair`: an operator of order at most two has
  `[[P, df_x], dg_x] s(x) = ([[P, f], g] s)(x)`.
* `TauCeti.sectionCommutatorSymbol_mvfderiv_of_order_two`: a second-order operator has
  `[[P, df_x], dg_x] s(x) = P(f g s)(x) - f(x) P(g s)(x) - g(x) P(f s)(x) + f(x) g(x) (P s)(x)`.
* `TauCeti.sectionPrincipalSymbol_eq_inv_two_smul_sectionCommutatorSymbol`: an operator of order
  at most two has `σ_geom(P)(ξ) = ½ [[P, ξ], ξ]`.
* `TauCeti.sectionPrincipalSymbol_comp`: principal symbols multiply under composition.
* `TauCeti.sectionPrincipalSymbol_comp_sectionPrincipalSymbol_eq_zero`: the principal symbols of a
  complex of differential operators form a complex.
* `TauCeti.sectionPrincipalSymbol_lie`: the principal symbol of `⁅P, Q⁆`, of order at most `m + k`,
  is the commutator of the principal symbols.
* `TauCeti.lie_mem_differentialOperators_iff_forall_commute`: on a boundaryless manifold, `⁅P, Q⁆`
  has order at most `n`, where `m + k = n + 1`, exactly when the principal symbols of `P` and `Q`
  commute at every covector; one direction holds at each interior point
  (`TauCeti.commute_sectionPrincipalSymbol_of_lie_mem_differentialOperators`).
* `TauCeti.lie_mem_differentialOperators_of_forall_sectionPrincipalSymbol_eq_smul_id`: commutators
  with an operator whose principal symbol is scalar lose one order.
* `TauCeti.sectionPrincipalSymbol_restrictScalars`: the principal symbol of a `C^∞(M)`-linear map,
  as an operator of order zero, is its fibre map.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19.
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {x : M}

/-! ### The commutator symbol -/

variable (I) in
/-- The commutator symbol of a differential operator `P : Γ(V) → Γ(W)` of order at most `m` at
an interior point `x`: the real multilinear map on the cotangent space `T_x*M` sending
`(df₁(x), …, dfₘ(x))` to the linear map `V_x → W_x`, `s(x) ↦ ([⋯[P, f₁], …, fₘ] s)(x)`
(`TauCeti.sectionCommutatorSymbol_mvfderiv`). It is symmetric
(`TauCeti.sectionCommutatorSymbol_comp_perm`) and `m!` times the polarization of the principal
symbol `TauCeti.sectionPrincipalSymbol`. -/
def sectionCommutatorSymbol (hx : I.IsInteriorPoint x) {m : ℕ} :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ TangentSpace I x →L[ℝ] ℝ)
        (V x →ₗ[ℝ] W x) where
  toFun P := ((smoothSectionFiberMap x).compMultilinearMap
      (commutatorSymbol ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m P)).compLinearMap
    fun _ ↦ covectorLift I hx
  map_add' P₁ P₂ := by ext; simp
  map_smul' c P := by ext; simp

/-- The commutator symbol at `(ξ₁, …, ξₘ)` is the fibre map at `x` of the iterated commutator with
the lifts of the covectors `ξᵢ`. -/
theorem sectionCommutatorSymbol_apply (hx : I.IsInteriorPoint x) {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (ξ : Fin m → TangentSpace I x →L[ℝ] ℝ) :
    sectionCommutatorSymbol I hx P ξ =
      smoothSectionFiberMap x (commutatorSymbol ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m P
        fun i ↦ covectorLift I hx (ξ i)) :=
  (rfl)

/-! ### The principal symbol -/

variable (I) in
/-- The principal symbol of a differential operator `P : Γ(V) → Γ(W)` of order at most `m` at an
interior point `x`, in the geometric convention: the homogeneous function of degree `m` on the
cotangent space `T_x*M` with values in `Hom(V_x, W_x)` given by
`σ_geom(P)(df_x) s(x) = (1 / m!) ([⋯[P, f], …, f] s)(x)`, with `m` copies of `f`
(`TauCeti.sectionPrincipalSymbol_mvfderiv`). Its polarization is `1 / m!` times the commutator
symbol `TauCeti.sectionCommutatorSymbol`. -/
def sectionPrincipalSymbol (hx : I.IsInteriorPoint x) {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (ξ : TangentSpace I x →L[ℝ] ℝ) : V x →ₗ[ℝ] W x :=
  (m.factorial : ℝ)⁻¹ • sectionCommutatorSymbol I hx P fun _ ↦ ξ

theorem sectionPrincipalSymbol_def (hx : I.IsInteriorPoint x) {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx P ξ =
      (m.factorial : ℝ)⁻¹ • sectionCommutatorSymbol I hx P fun _ ↦ ξ :=
  (rfl)

/-! ### Values at differentials of functions -/

/-- The commutator symbol at `x`, evaluated on the differentials at `x` of smooth functions
`f₁, …, fₘ` and on the value at `x` of a smooth section `s`, is the value at `x` of the iterated
commutator `[⋯[P, f₁], …, fₘ] s`. -/
theorem sectionCommutatorSymbol_mvfderiv (hx : I.IsInteriorPoint x) {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (f : Fin m → C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    sectionCommutatorSymbol I hx P (fun i ↦ mvfderiv I (f i) x) (s x) =
      commutatorSymbol ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m P f s x := by
  have h := apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top
    (commutatorSymbol_covectorLift_sub_mem_smul_top hx P f s)
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h
  rwa [sectionCommutatorSymbol_apply, smoothSectionFiberMap_apply]

/-- The principal symbol at the differential of `f`, applied to the value at `x` of a section
`s`, is `1 / m!` times the value at `x` of the `m`-fold commutator `[⋯[P, f], …, f] s`. -/
theorem sectionPrincipalSymbol_mvfderiv (hx : I.IsInteriorPoint x) {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    sectionPrincipalSymbol I hx P (mvfderiv I f x) (s x) =
      (m.factorial : ℝ)⁻¹ •
        (smulCommutator ℝ f ^ m) (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) s x := by
  rw [sectionPrincipalSymbol_def, LinearMap.smul_apply,
    sectionCommutatorSymbol_mvfderiv hx P (fun _ ↦ f) s, commutatorSymbol_const_apply]

section FiniteRank

variable [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle F'' U] [VectorBundle ℝ F'' U]

end FiniteRank

end TauCeti
