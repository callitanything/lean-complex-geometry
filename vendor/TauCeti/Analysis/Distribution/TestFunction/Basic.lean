/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/TestFunction/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Topology.Instances.RealVectorSpace
import TauCeti.Topology.OpenPartialHomeomorph.Support

/-!
# Basic facts about test functions

A test function on `Ω` supported in an open set `Ω' ≤ Ω` is the extension by zero
(`TestFunction.monoCLM`) of a test function on `Ω'`. A test function on `Ω` times a function that
is `C^n` on `Ω`, with no condition off `Ω`, is again a test function on `Ω`.

Let `F` be a space with a finite basis `(bᵢ)` over a complete normed field `𝕜` that is a normed
`ℝ`-algebra acting compatibly on `F`, such as `ℝ` or `ℂ`. An `F`-valued test function `φ` has the
`𝕜`-valued components `bᵢ* ∘ φ`, obtained by postcomposition with the coordinate functionals of
the basis, and is recovered from them as
`φ = ∑ᵢ (bᵢ* ∘ φ) • bᵢ`. Conversely, for a `𝕜`-valued test function `ψ` and a vector `v : F`, any
continuous `𝕜`-linear functional `f` on `F` sends the test function `ψ • v` to the multiple
`f v • ψ`; in particular the components of `ψ • v` are the multiples `b.repr v i • ψ`. These
identities reduce statements about `F`-valued test functions to statements about scalar-valued
ones. Pointwise complex conjugation,
postcomposition with `Complex.conjCLE`, is an involution on complex test functions. On an
infinite-dimensional space every test function is zero (Riesz).

For an open partial homeomorphism `e : M → E`, such as a chart of a manifold, a test function `φ`
on the target of `e` has a compact support `e⁻¹(supp φ)` in `M`, which bounds the support of every
function on `M` vanishing off the source of `e` and wherever `φ ∘ e` vanishes.

## Main declarations

* `TestFunction.monoCLM_eq_id`: extension by zero from `Ω` to itself is the identity.
* `TestFunction.coe_monoCLM_of_le`: the inclusion `monoCLM` to a lower regularity and a larger
  open set does not change the underlying function.
* `TestFunction.congrCLE`: test functions on equal open sets, identified by `monoCLM` in both
  directions.
* `TestFunction.exists_monoCLM_eq_of_tsupport_subset`: a test function supported in a smaller
  open set is the extension by zero of a test function on that set.
* `TestFunction.exists_coe_eq_of_tsupport_subset`: a function `C^n` on `Ω` and supported in the
  support of a test function on `Ω` is a test function on `Ω`.
* `TestFunction.exists_coe_eq_smul_of_contDiffOn`: the product of a `C^n` test function on `Ω`
  with a function `C^n` on `Ω` is a `C^n` test function on `Ω`.
* `TestFunction.tsupport_subset_inter_of_apply_eq_smul`: a test function with values `g x • φ x`
  is supported in the supports of `g` and of `φ`.
* `TestFunction.sdiff_tsupport_nonempty_of_not_isCompact`: on a noncompact domain `Ω`, a test
  function vanishes on the nonempty set `Ω ∖ tsupport φ`.
* `TestFunction.eq_zero_of_not_finiteDimensional`: on an infinite-dimensional space every test
  function is zero.
* `TestFunction.postcompCLM_postcompCLM`: postcomposing with `L₁` and then with `L₂` is
  postcomposing with `L₂ ∘L L₁`.
* `TestFunction.postcompCLM_conj_postcompCLM_conj`: conjugating a complex test function twice
  gives it back.
* `TestFunction.sum_postcompCLM_toSpanSingleton_coord`: an `F`-valued test function is the sum
  of its components in a basis, times the basis vectors.
* `TestFunction.postcompCLM_postcompCLM_toSpanSingleton`: a continuous linear functional applied
  to `ψ • v`.
* `OpenPartialHomeomorph.isCompact_symm_image_tsupport`: the image `e⁻¹(supp φ)` of the support of
  a test function on the target of `e` is compact.
* `OpenPartialHomeomorph.symm_image_tsupport_subset_source`: the image `e⁻¹(supp φ)` lies in the
  source of `e`.
* `OpenPartialHomeomorph.hasCompactSupport_and_tsupport_subset_source_of_subset`: a function on
  `M` supported in `e⁻¹(supp φ)` has compact support inside the source of `e`.
* `OpenPartialHomeomorph.tsupport_subset_symm_image_tsupport`: a function on `M` vanishing off the
  source of `e` and wherever `φ ∘ e` vanishes is supported in `e⁻¹(supp φ)`.
* `TestFunction.compOfIsProperMap`: the composite of a `C^n` test function on `Ω` with a proper
  map that is `C^n` on the preimage of `Ω`, with its values, support bound, behaviour under
  identity and composition, and linearity.
* `TestFunction.compOfIsClosedEmbedding`: the pullback of a `C^n` test function on `Ω` along a
  closed embedding `f` that is `C^n` on `f ⁻¹' Ω`, the case of `TestFunction.compOfIsProperMap`
  with target `f ⁻¹' Ω`, with its support bound and linearity, and
  `TestFunction.lineTestFunction`: its restriction `t ↦ ψ (y + t • e)` to an affine line, the
  pullback along the closed embedding `TauCeti.isClosedEmbedding_add_smul_left`.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousLinearMap Topology
open scoped Distributions BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- Repackaging a test function with support in `K` and including it back recovers the original
function. -/
@[simp]
theorem ofSupportedInCLM_of_support_subset (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {K : Compacts E} (hK : (K : Set E) ⊆ Ω)
    (φ : 𝓓^{n}(Ω, F)) (hφ : Function.support φ ⊆ (K : Set E)) :
    ofSupportedInCLM 𝕜 hK (ContDiffMapSupportedIn.of_support_subset φ.contDiff hφ) = φ := by
  ext x
  simp [ContDiffMapSupportedIn.coe_of_support_subset]

/-- Extension by zero from `Ω` to itself is the identity, for any nontrivially normed field `𝕜`
over `ℝ` acting compatibly on `F`. -/
@[simp]
theorem monoCLM_eq_id {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [Algebra ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 F] :
    (monoCLM 𝕜 : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F)) = ContinuousLinearMap.id 𝕜 _ :=
  ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun x ↦ by simp

/-- For `n₂ ≤ n₁` and `Ω₁ ≤ Ω₂`, the inclusion `monoCLM` of test functions of class `C^{n₁}` on
`Ω₁` into those of class `C^{n₂}` on `Ω₂` does not change the underlying function, for any
nontrivially normed field `𝕜` over `ℝ` acting compatibly on `F`. -/
theorem coe_monoCLM_of_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n₁ n₂ : ℕ∞} {Ω₁ Ω₂ : Opens E} (hn : n₂ ≤ n₁)
    (hΩ : Ω₁ ≤ Ω₂) (f : 𝓓^{n₁}(Ω₁, F)) : ⇑(monoCLM 𝕜 f : 𝓓^{n₂}(Ω₂, F)) = f := by
  simp [monoCLM_apply, hn, hΩ]

/-- A function that is `C^n` on `Ω` and supported in the support of a test function on `Ω` is a
`C^n` test function on `Ω`. No condition off `Ω` is needed, since the function vanishes near every
point outside its support. -/
theorem exists_coe_eq_of_tsupport_subset {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ∞} {f : E → F} (hf : ContDiffOn ℝ n f Ω) {φ : 𝓓^{m}(Ω, G)}
    (h : tsupport f ⊆ tsupport φ) : ∃ ψ : 𝓓^{n}(Ω, F), ⇑ψ = f :=
  ⟨⟨f, hf.contDiff_of_tsupport_subset Ω.isOpen (h.trans φ.tsupport_subset),
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans φ.tsupport_subset⟩, rfl⟩

/-- **A test function times a function `C^n` on `Ω` is a test function.** If `g` is `C^n` on
`Ω`, with no condition off `Ω`, and `φ ∈ 𝓓^{n}(Ω, F)`, then `x ↦ g x • φ x` is again a `C^n` test
function on `Ω`: it is `C^n` on `Ω`, which contains the support of `φ`. The multiplier may take
values in any normed ring `R` that is a real normed space and acts continuously on `F`, such as
`ℂ` acting on a complex test function. No compatibility between the real structures and the
action, and no bound on its norm, is assumed. -/
theorem exists_coe_eq_smul_of_contDiffOn {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    [Module R F] [ContinuousSMul R F] {g : E → R}
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) : ∃ ψ : 𝓓^{n}(Ω, F), ⇑ψ = fun x => g x • φ x :=
  ⟨⟨fun x => g x • φ x, by
      simpa only [lsmulReal_apply] using (lsmulReal R F).contDiff_of_tsupport_subset_right hg
        φ.contDiff.contDiffOn Ω.isOpen φ.tsupport_subset, φ.hasCompactSupport.smul_left,
    (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩, rfl⟩

/-- A test function with values `g x • φ x` is supported both in the support of `g` and in the
support of `φ`. This bounds the support of every multiple of a test function, whatever operator
produces it. -/
theorem tsupport_subset_inter_of_apply_eq_smul {R : Type*} [Zero R] [SMulWithZero R F]
    {Ω' : Opens E} {m : ℕ∞} {g : E → R}
    {φ : 𝓓^{m}(Ω', F)} {ψ : 𝓓^{n}(Ω, F)} (h : ∀ x, ψ x = g x • φ x) :
    tsupport ψ ⊆ tsupport g ∩ tsupport φ := by
  rw [funext h]
  exact Set.subset_inter (tsupport_smul_subset_left g φ) (tsupport_smul_subset_right g φ)

/-- On an infinite-dimensional space every test function is zero: a nonzero continuous function
with compact support forces finite dimension (Riesz,
`HasCompactSupport.eq_zero_or_finiteDimensional`). -/
theorem eq_zero_of_not_finiteDimensional (φ : 𝓓^{n}(Ω, F)) (hE : ¬FiniteDimensional ℝ E) :
    φ = 0 :=
  DFunLike.coe_injective <|
    (φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hE

/-- Postcomposing a test function with `L₁` and then with `L₂` is postcomposing it with
`L₂ ∘L L₁`. Unlike `SchwartzMap.postcompCLM_postcompCLM`, this is not a simp lemma: it would merge
the factors of the basis expansion in `sum_postcompCLM_toSpanSingleton_coord` into composites such
as `toSpanSingleton ℝ (b i) ∘L b.coord i`, which simp cannot evaluate further. -/
theorem postcompCLM_postcompCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H] (L₁ : F →L[𝕜] G) (L₂ : G →L[𝕜] H)
    (φ : 𝓓^{n}(Ω, F)) :
    postcompCLM L₂ (postcompCLM L₁ φ) = postcompCLM (L₂ ∘L L₁) φ :=
  rfl

/-- An `F`-valued test function `φ` is the sum of its components `bᵢ* ∘ φ` in a finite basis `b`
of `F` over a complete normed field `𝕜` that is a normed `ℝ`-algebra acting compatibly on `F`, each
multiplied by the corresponding basis vector `bᵢ`. The basis makes `F` finite-dimensional, so the
coordinate functionals `bᵢ*` are continuous. -/
theorem sum_postcompCLM_toSpanSingleton_coord {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 F) (φ : 𝓓^{n}(Ω, F)) :
    letI : FiniteDimensional 𝕜 F := b.finiteDimensional_of_finite
    ∑ i, postcompCLM (toSpanSingleton 𝕜 (b i))
      (postcompCLM (b.coord i).toContinuousLinearMap φ) = φ := by
  ext x
  simp only [sum_apply, postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  exact b.sum_repr (φ x)

/-- A continuous `𝕜`-linear functional `f` on `F` sends the test function `ψ • v` to `f v • ψ`. -/
@[simp]
theorem postcompCLM_postcompCLM_toSpanSingleton {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (f : F →L[𝕜] 𝕜)
    (ψ : 𝓓^{n}(Ω, 𝕜)) (v : F) :
    postcompCLM f (postcompCLM (toSpanSingleton 𝕜 v) ψ) = f v • ψ := by
  ext x
  rw [postcompCLM_postcompCLM, postcompCLM_apply]
  simp [mul_comm]

end TestFunction

namespace OpenPartialHomeomorph

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
  {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M E)

/-- The image of the support of a test function on the target of `e` under the inverse of `e` is
compact. -/
theorem isCompact_symm_image_tsupport (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) :
    IsCompact (e.symm '' tsupport φ) :=
  e.isCompact_symm_image_tsupport_of_hasCompactSupport φ.hasCompactSupport φ.tsupport_subset

/-- The image of the support of a test function on the target of `e` under the inverse of `e` lies
in the source of `e`. -/
theorem symm_image_tsupport_subset_source (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) :
    e.symm '' tsupport φ ⊆ e.source :=
  (e.mapsTo_symm.mono_left φ.tsupport_subset).image_subset

/-- A function on `M` vanishing off the source of `e` and at the points `x` with `φ (e x) = 0` is
supported in the image of the support of `φ` under the inverse of `e`. -/
theorem tsupport_subset_symm_image_tsupport [T2Space M] {G : Type*} [Zero G] {g : M → G}
    (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) (hg : ∀ x ∈ e.source, φ (e x) = 0 → g x = 0)
    (hg0 : ∀ x ∉ e.source, g x = 0) : tsupport g ⊆ e.symm '' tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (e.isCompact_symm_image_tsupport φ).isClosed
  have hxs : x ∈ e.source := by_contra fun h ↦ hx (hg0 x h)
  exact ⟨e x, subset_tsupport _ fun h ↦ hx (hg x hxs h), e.left_inv hxs⟩

end OpenPartialHomeomorph
