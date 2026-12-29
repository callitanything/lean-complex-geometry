/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/ComplexModule.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.RingTheory.Derivation.DifferentialOperator
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support.Local

/-!
# Sections of complex bundles as modules over complex-valued functions

Let `V` be a complex vector bundle over a real manifold `M`, and let
`A_ℂ = C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯` be the complex-valued `C^n` functions on `M`, where differentiability
is taken over `ℝ`, so they are not required to be holomorphic. Pointwise multiplication makes
the `C^n` sections of `V` an `A_ℂ`-module (`ContMDiffSection.instModuleContMDiffMapOfNormedAlgebra`,
for the extension `ℝ ⊆ ℂ`). This is the module on which complex differential operators between
complex bundles over a real base act, in the same way as `ContMDiffSection.instModuleContMDiffMap`
makes sections of a real bundle a module over the real functions. This file relates the
`A_ℂ`-action to the complex structure of the fibres and to complexification.

Complex scalars act through constant functions and real functions through their complex
inclusion. Writing `J s = I • s` for fibrewise multiplication by `i`, a function
`u + i v` acts by `(u + i v) • s = u • s + v • J s`
(`ContMDiffSection.smul_eq_re_smul_add_im_smul_I_smul`). On the complexification `ℂ ⊗[ℝ] E` of a
real bundle `E`, the real and imaginary parts of `(u + i v) • σ` are `u Re σ - v Im σ` and
`u Im σ + v Re σ`. On a real section `s`, this reads
`(u + i v) • (1 ⊗ s) = 1 ⊗ (u • s) + i ⊗ (v • s)`
(`ContMDiffSection.smul_function_oneTmulLinearMap_of_normedAlgebra`). The identification of
`ℂ ⊗[ℝ] Γ(E)` with the sections of `ℂ ⊗[ℝ] E` intertwines the real function actions.

A complex differential operator between sections of complex bundles, of finite order in
Grothendieck's sense for commutators with multiplication by elements of `A_ℂ`, is local: `P s`
vanishes near every point near which `s` vanishes
(`TauCeti.complexDifferentialOperators_section_apply_eq_zero_of_eventuallyEq`), so it does not
enlarge closed supports
(`TauCeti.tsupport_complexDifferentialOperators_section_apply_subset`). In particular an
`A_ℂ`-linear operator is local (`TauCeti.apply_eq_zero_of_map_smul`). When the real structures of
the fibres are those underlying their complex structures, a real function acts on sections as its
complex inclusion does, so such an operator is also, as a real-linear operator, a differential
operator of the same order for commutators with real-valued functions
(`TauCeti.restrictScalars_mem_differentialOperators_of_complex`), and its iterated commutators with
a real function are those of the complex operator with the function's complex inclusion
(`TauCeti.smulCommutator_pow_restrictScalars_ofReal`). Conversely a complex-linear operator which
is a real differential operator of order at most `m` is a complex one
(`TauCeti.restrictScalars_mem_differentialOperators_iff`), since the commutator with `u + i v` is
the commutator with `u` plus `i` times the commutator with `v`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §10.
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2.
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff TensorProduct

namespace ContMDiffSection

/-! ### Complex-valued functions on real manifolds -/

section Complex

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {n : ℕ∞ω} {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

/-- Complex scalars, acting on complex-valued functions through constant functions, and these
functions form a tower on sections. -/
instance instIsScalarTowerComplexContMDiffMap :
    IsScalarTower ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^n⟮I; F, V⟯ where
  smul_assoc c f s := by ext x; simp [mul_smul]

variable [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [∀ x, IsScalarTower ℝ ℂ (V x)]

/-- A real function, viewed as a complex function, acts on sections by the real function
action. -/
@[simp]
theorem ofReal_smul (f : C^n⟮I, M; ℝ⟯) (s : Cₛ^n⟮I; F, V⟯) :
    ContMDiffMap.ofReal f • s = f • s :=
  ext fun x ↦ by simpa using algebraMap_smul ℂ (f x) (s x)

end Complex

/-! ### Sections of a complexified real bundle -/

section Complexification

open TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

/-- Taking real parts commutes with the real function action. -/
@[simp]
theorem realPartLinearMap_smul_function (f : C^n⟮IB, B; ℝ⟯)
    (σ : Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯) :
    realPartLinearMap IB F n E (f • σ) = f • realPartLinearMap IB F n E σ :=
  ext fun x ↦ by simp

/-- Taking imaginary parts commutes with the real function action. -/
@[simp]
theorem imaginaryPartLinearMap_smul_function (f : C^n⟮IB, B; ℝ⟯)
    (σ : Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯) :
    imaginaryPartLinearMap IB F n E (f • σ) = f • imaginaryPartLinearMap IB F n E σ :=
  ext fun x ↦ by simp

/-- The real inclusion `s ↦ 1 ⊗ s` commutes with the real function action. -/
@[simp]
theorem oneTmulLinearMap_smul_function (f : C^n⟮IB, B; ℝ⟯) (s : Cₛ^n⟮IB; F, E⟯) :
    oneTmulLinearMap IB F n E (f • s) = f • oneTmulLinearMap IB F n E s :=
  ext fun x ↦ by simp [TensorProduct.tmul_smul]

end Complexification

end ContMDiffSection

/-! ### Operators linear over complex-valued functions are local -/

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : M → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℝ F V]
  [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] {W : M → Type*}
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [VectorBundle ℝ F' W]
  [VectorBundle ℂ F' W]

open scoped Topology

/-- **Complex differential operators between sections are local.** A complex-linear operator
`P : Γ(V) → Γ(W)` between sections of complex bundles which is a differential operator of order at
most `m` in Grothendieck's sense, for commutators with multiplication by complex-valued smooth
functions, is local: `P s` vanishes at every point near which `s` vanishes. -/
theorem complexDifferentialOperators_section_apply_eq_zero_of_eventuallyEq {m : ℕ}
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', W⟯}
    (hP : P ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {s : Cₛ^∞⟮I; F, V⟯} {x : M} (hs : ∀ᶠ y in 𝓝 x, s y = 0) :
    P s x = 0 := by
  -- A bump function `ρ` at `x` supported where `s = 0` has `ρ s = 0` and `ρ(x) = 1`.
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hs).mem_iff.mp hs
  set g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.ofReal ⟨ρ, ρ.contMDiff⟩
  -- `ofReal_apply`, up to the coercion of the bundled bump function `⟨ρ, _⟩`, which is `ρ`.
  have hg (y : M) : g y = ρ y := ContMDiffMap.ofReal_apply _ y
  have hgs : g • s = 0 := by
    ext y
    by_cases hy : ρ y = 0
    · simp [hg, hy]
    · simp [show s y = 0 from hρ hy]
  -- `0 = P (g s) = [P, g] s + g P s`, and the commutator `[P, g]` has lower order, so it vanishes
  -- at `x` by induction, while `g x = 1`.
  induction m generalizing P with
  | zero =>
    have hx := congrArg (· x) (mem_differentialOperators_zero_iff.1 hP g s)
    simpa [hgs, hg, ρ.eq_one] using hx.symm
  | succ m ih =>
    have hx := congrArg (· x) (apply_smul_eq_smulCommutator_add g P s)
    simp only [hgs, map_zero, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra, hg, ρ.eq_one,
      ih (smulCommutator_mem_differentialOperators hP g)] at hx
    simpa using hx.symm

end TauCeti

/-! ### Complex differential operators as real differential operators -/

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : M → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] {W : M → Type*}
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W] {n : ℕ∞ω}

/-- **Complex differential operators are real differential operators.** Let the real structures
of the fibres of `V` and `W` be those underlying their complex structures. A complex-linear
operator `P` between the `C^n` sections of `V` and `W` which is a differential operator of order
at most `m` in Grothendieck's sense, for commutators with multiplication by complex-valued `C^n`
functions, is, as a real-linear operator, a differential operator of order at most `m` for
commutators with multiplication by real-valued `C^n` functions. Indeed a real function acts on
sections as its complex inclusion does (`ContMDiffSection.ofReal_smul`). -/
theorem restrictScalars_mem_differentialOperators_of_complex {m : ℕ}
    {P : Cₛ^n⟮I; F, V⟯ →ₗ[ℂ] Cₛ^n⟮I; F', W⟯}
    (hP : P ∈ differentialOperators ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^n⟮I; F, V⟯ Cₛ^n⟮I; F', W⟯ m) :
    P.restrictScalars ℝ ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯ Cₛ^n⟮I; F, V⟯ Cₛ^n⟮I; F', W⟯ m :=
  comp_comp_mem_differentialOperators (ρ := LinearMap.id) (σ := LinearMap.id)
    (fun b ↦ ⟨ContMDiffMap.ofReal b, fun s ↦ by simp, fun s ↦ by simp⟩)
    (restrictScalars_mem_differentialOperators hP)

/-- The `k`-fold commutator with a real function `f` of the real operator underlying `P` is the
real operator underlying the `k`-fold commutator of `P` with `f` viewed as a complex function,
since real functions act on sections through their complex inclusions. -/
theorem smulCommutator_pow_restrictScalars_ofReal {k : ℕ}
    (P : Cₛ^n⟮I; F, V⟯ →ₗ[ℂ] Cₛ^n⟮I; F', W⟯) (f : C^n⟮I, M; ℝ⟯) :
    (smulCommutator ℝ f ^ k) (P.restrictScalars ℝ) =
      ((smulCommutator ℂ (ContMDiffMap.ofReal f) ^ k) P).restrictScalars ℝ := by
  have h : (smulCommutator ℝ (ContMDiffMap.ofReal f) :
      Module.End ℝ (Cₛ^n⟮I; F, V⟯ →ₗ[ℝ] Cₛ^n⟮I; F', W⟯)) = smulCommutator ℝ f :=
    LinearMap.ext fun D ↦ LinearMap.ext fun s ↦ by simp
  rw [← h, smulCommutator_pow_restrictScalars]

end TauCeti
