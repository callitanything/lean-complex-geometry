/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialOperator/LaplaceType/Section.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Laplace-type operators between sections of a vector bundle

Let `V` be a smooth real vector bundle of finite rank over a finite-dimensional Hausdorff manifold
`M` with a Riemannian metric. A differential operator `P : Γ(V) → Γ(V)` of order at most two, in
Grothendieck's sense (`TauCeti.differentialOperators`), is of *Laplace type* with constant `c > 0`
if its principal symbol in the Fourier convention is `ξ ↦ c ‖ξ‖² Id`, where `‖ξ‖` is the norm the
metric induces on the cotangent space. Since `∂ⱼ` has Fourier symbol `i ξⱼ`, for an operator of
order two this is the condition `σ_geom(P)(ξ) = -(c ‖ξ‖²) Id` on the geometric principal symbol
`TauCeti.sectionPrincipalSymbol`, defined by iterated commutators with multiplication operators.
This is the vector bundle version of `TauCeti.IsLaplaceType`, which treats operators on the smooth
functions. The products `D* D` of operators of Dirac type with their formal adjoints are of Laplace
type with constant `1` (`TauCeti.IsDiracType.isSectionLaplaceType_comp`). Connection Laplacians
`∇*∇` have the same principal symbol: their double commutators with multiplication by `f` are
`-2 ‖df‖²` (`CovariantDerivative.roughLaplacian_smul_smul_sub_self`).

An operator of Laplace type is elliptic: its principal symbol is invertible at every nonzero
covector.

## Main definitions

* `TauCeti.IsSectionLaplaceType P c`: `P` is of Laplace type with constant `c`.

## Main results

* `TauCeti.IsSectionLaplaceType.smul`: positive rescaling multiplies the constant.
* `TauCeti.IsSectionLaplaceType.add_of_mem_differentialOperators_one`: perturbations of order at
  most one keep the Laplace type.
* `TauCeti.IsSectionLaplaceType.unique`: over a manifold of positive dimension, the constant is
  determined by the operator as soon as some fibre over an interior point is nonzero.
* `TauCeti.IsSectionLaplaceType.sectionPrincipalSymbol_bijective`: operators of Laplace type are
  elliptic.
* `TauCeti.IsSectionLaplaceType.sectionPrincipalSymbol_injective_of_comp`,
  `TauCeti.IsSectionLaplaceType.sectionPrincipalSymbol_surjective_of_comp`: if `Q ∘ P` is of
  Laplace type, for operators `P` and `Q` of order at most one, then the principal symbols of `P`
  and `Q` are injective and surjective at every nonzero covector.
* `TauCeti.IsSectionLaplaceType.lie_mem_differentialOperators`: on a boundaryless manifold, the
  commutator of an operator of Laplace type with an operator of order at most `k` has order at
  most `k + 1`.
* `TauCeti.IsSectionLaplaceType.restrictSectionDifferentialOperators`: the restriction of an
  operator of Laplace type to an open subset, with the inherited metric, is of Laplace type with the
  same constant.
* `TauCeti.isSectionLaplaceType_of_smulCommutator_smulCommutator`: an operator whose double
  commutators with multiplication by `f` and `g` are multiplication by `-2 ⟪grad f, grad g⟫` is of
  Laplace type with constant `1`, of order at most two
  (`TauCeti.mem_differentialOperators_two_of_smulCommutator_smulCommutator`) and with geometric
  principal symbol `-‖ξ‖² Id` (`TauCeti.sectionPrincipalSymbol_of_smulCommutator_smulCommutator`).

## References

* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (generalized Laplacians, Definition 2.2).
* P. B. Gilkey, *The spectral geometry of operators of Dirac and Laplace type*, in Handbook of
  Global Analysis, Elsevier, 2008, §2 (operators of Laplace type).
-/

public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- A differential operator `P : Γ(V) → Γ(V)` of order at most two between the smooth sections of
a vector bundle over a Riemannian manifold is of **Laplace type** with constant `c` if `0 < c` and,
at every interior point `x`, its principal symbol in the Fourier convention is `ξ ↦ c ‖ξ‖² Id`, the
norm being the one the metric induces on `T_x*M`. The Fourier symbol of `∂ⱼ` is `i ξⱼ`, so for
operators of order two the Fourier principal symbol is `-1` times the geometric one
`TauCeti.sectionPrincipalSymbol`, and the condition reads `σ_geom(P)(ξ) = -(c ‖ξ‖²) Id`. -/
def IsSectionLaplaceType
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
    sectionPrincipalSymbol I hx P ξ = -(c * ‖ξ‖ ^ 2) • LinearMap.id

variable {P Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2} {c c' : ℝ}

theorem isSectionLaplaceType_iff : IsSectionLaplaceType P c ↔
    0 < c ∧ ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ),
      sectionPrincipalSymbol I hx P ξ = -(c * ‖ξ‖ ^ 2) • LinearMap.id :=
  Iff.rfl

/-- The constant of an operator of Laplace type is positive. -/
theorem IsSectionLaplaceType.pos (hP : IsSectionLaplaceType P c) : 0 < c :=
  hP.1

/-- The geometric principal symbol of an operator of Laplace type with constant `c` is
`ξ ↦ -(c ‖ξ‖²) Id` at every interior point. -/
theorem IsSectionLaplaceType.sectionPrincipalSymbol_eq (hP : IsSectionLaplaceType P c) {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx P ξ = -(c * ‖ξ‖ ^ 2) • LinearMap.id :=
  hP.2 x hx ξ

/-- **Operators of Laplace type are elliptic**: at every nonzero covector `ξ` at an interior point,
the principal symbol `-(c ‖ξ‖²) Id` is bijective. -/
theorem IsSectionLaplaceType.sectionPrincipalSymbol_bijective (hP : IsSectionLaplaceType P c)
    {x : M} (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective (sectionPrincipalSymbol I hx P ξ) := by
  have hξ := (norm_pos_iff (E := TangentSpace I x →L[ℝ] ℝ)).2 hξ
  have hc : -(c * ‖ξ‖ ^ 2) ≠ 0 := neg_ne_zero.2 (mul_pos hP.pos (pow_pos hξ 2)).ne'
  rw [hP.sectionPrincipalSymbol_eq hx]
  exact ⟨fun v w h ↦ smul_right_injective (V x) hc h, fun v ↦ ⟨(-(c * ‖ξ‖ ^ 2))⁻¹ • v, by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩⟩

section Comp

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]

end Comp

/-! ### Operators with the double commutators of a Laplacian -/

section DoubleCommutator

variable {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- An operator whose double commutators with multiplication by smooth functions `f` and `g` are
multiplication by `-2 ⟪grad f, grad g⟫` is a differential operator of order at most two. -/
theorem mem_differentialOperators_two_of_smulCommutator_smulCommutator
    (hP : ∀ (f g : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (x : M),
      smulCommutator ℝ g (smulCommutator ℝ f P) s x =
        -(2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • s x) :
    P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦ mem_differentialOperators_succ_iff.2
    fun g ↦ mem_differentialOperators_zero_iff.2 fun a s ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [hP, ContMDiffSection.smul_apply, smul_comm (a x)]

/-- An operator whose double commutators with multiplication by smooth functions `f` and `g` are
multiplication by `-2 ⟪grad f, grad g⟫` has geometric principal symbol `ξ ↦ -‖ξ‖² Id`, the norm
being the one the metric induces on `T_x*M`. -/
theorem sectionPrincipalSymbol_of_smulCommutator_smulCommutator
    (hP : ∀ (f g : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (x : M),
      smulCommutator ℝ g (smulCommutator ℝ f P) s x =
        -(2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • s x)
    {x : M} (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx
        ⟨P, mem_differentialOperators_two_of_smulCommutator_smulCommutator hP⟩ ξ =
      -(‖ξ‖ ^ 2) • LinearMap.id := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) (V := V) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv, pow_two,
    mul_apply_eq_comp, hP, real_inner_self_eq_norm_sq, Manifold.norm_mgradient_eq_norm_mvfderiv,
    Nat.factorial_two, LinearMap.smul_apply, LinearMap.id_apply]
  module

/-- An operator whose double commutators with multiplication by smooth functions `f` and `g` are
multiplication by `-2 ⟪grad f, grad g⟫` is of Laplace type with constant `1`. -/
theorem isSectionLaplaceType_of_smulCommutator_smulCommutator
    (hP : ∀ (f g : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (x : M),
      smulCommutator ℝ g (smulCommutator ℝ f P) s x =
        -(2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • s x) :
    IsSectionLaplaceType ⟨P, mem_differentialOperators_two_of_smulCommutator_smulCommutator hP⟩ 1 :=
  isSectionLaplaceType_iff.2 ⟨one_pos, fun _ hx ξ ↦ by
    rw [sectionPrincipalSymbol_of_smulCommutator_smulCommutator hP hx, one_mul]⟩

end DoubleCommutator

end TauCeti
