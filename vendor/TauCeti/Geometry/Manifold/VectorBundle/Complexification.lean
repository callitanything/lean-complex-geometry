/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Complexification.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Topology.VectorBundle.Complexification
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# `C^n` complex vector bundles over real manifolds and complexification of `C^n` sections

Over a real charted space `(B, IB)`, fibrewise multiplication by `Complex.I` on a complex vector
bundle `W : B → Type*` defines `TauCeti.smulIDiffeomorph` (specializing
`TauCeti.vectorBundleScalarDiffeomorph`) and `TauCeti.contMDiff_smulIEquiv_bundle`.

For any real `C^n` vector bundle `E : B → Type*` with model fibre `F` whose complexified fibres
`ℂ ⊗[ℝ] E x` carry `TauCeti.IsComplexificationTopology (E x)`, we establish
`TauCeti.instContMDiffVectorBundleComplexification` (without finite rank or `[IsManifold IB n B]`),
`TauCeti.contMDiffWithinAt_complexification_totalSpace_iff`,
`TauCeti.contMDiff_complexification_section_iff`, `TauCeti.tmulConjDiffeomorph`,
`TauCeti.complexificationTotalSpaceDiffeomorphProd`, `ContMDiffSection.complexificationEquiv`,
`ContMDiffSection.complexificationEquivProd`, and `ContMDiffSection.conjEquiv`.
The real sections identify with the existing native fixed-point submodule through
`ContMDiffSection.realPointsConjEquiv`; real/imaginary pairs compute multiplication by `I` and
conjugation without any extra smooth-bundle assumptions.
A complex space of sections cut out by a condition on real and imaginary parts, `K = ℂ ⊗ S`, has
complex dimension the real dimension of `S`
(`ContMDiffSection.finrank_eq_finrank_of_forall_mem_iff`).
The canonical complex-linear extension of any smooth real bundle map is smooth on the actual
complexification total space (`TauCeti.contMDiff_liftBaseChangeComplex_totalSpace`), with no
injectivity, maximality or finite-rank assumption.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 and §2.6.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §10.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Set Topology
open scoped Bundle ContDiff Manifold TensorProduct

/-! ### Multiplication by `i` on complex vector bundles over real manifolds -/

namespace TauCeti

section SmulIBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  {n : ℕ∞ω} {W : B → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℂ G W]

variable [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousConstSMul ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ G W]

end SmulIBundle

/-! ### Complexification of real `C^n` vector bundles -/

section ComplexificationBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

/-- If `E` is a real `C^n` vector bundle over `(B, IB)`, then its complexification
`fun x ↦ ℂ ⊗[ℝ] E x` is a `C^n` vector bundle with model fibre `Complexification F`. Neither
`[IsManifold IB n B]` nor finite rank is needed. -/
instance instContMDiffVectorBundleComplexification [ContMDiffVectorBundle n F E IB] :
    ContMDiffVectorBundle n (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) IB where
  contMDiffOn_coordChangeL := by
    intro e₁' e₂' he₁' he₂'
    obtain ⟨e, he, rfl⟩ := mem_trivializationAtlas_complexification_iff.mp he₁'
    obtain ⟨e', he', rfl⟩ := mem_trivializationAtlas_complexification_iff.mp he₂'
    have : MemTrivializationAtlas e := he
    have : MemTrivializationAtlas e' := he'
    let L : (F →L[ℝ] F) →L[ℝ] (Complexification F →L[ℝ] Complexification F) :=
      (ContinuousLinearMap.restrictScalarsL ℂ (Complexification F) (Complexification F) ℝ ℝ).comp
        (ContinuousLinearMap.complexifyₗᵢ F F).toContinuousLinearMap
    rw [e.baseSet_complexification, e'.baseSet_complexification]
    refine ((L.contDiff (n := n)).contMDiff.comp_contMDiffOn
      (contMDiffOn_coordChangeL (IB := IB) (n := n) e e')).congr fun b hb ↦ ?_
    simp [L, e.coordChangeL_real_complexification e' hb, ContinuousLinearMap.complexifyₗᵢ_apply]

section RegularityCharacterization

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A map into the total space of `fun x ↦ ℂ ⊗[ℝ] E x` is `C^n` within `s` at `x₀` if and only if
its fibrewise real and imaginary parts into `TotalSpace F E` are `C^n` within `s` at `x₀`. -/
theorem contMDiffWithinAt_complexification_totalSpace_iff
    {f : M → TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x} {s : Set M} {x₀ : M} :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, Complexification F)) n f s x₀ ↔
      ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
        (fun y ↦ (⟨(f y).proj, realPart (E (f y).proj) (f y).snd⟩ : TotalSpace F E)) s x₀ ∧
      ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
        (fun y ↦ (⟨(f y).proj, imaginaryPart (E (f y).proj) (f y).snd⟩ : TotalSpace F E)) s x₀ := by
  simp only [Bundle.contMDiffWithinAt_totalSpace_iff, ← and_and_left]
  refine and_congr_right fun hb ↦ ?_
  have hx₀ : (f x₀).proj ∈ (trivializationAt F E (f x₀).proj).baseSet :=
    mem_baseSet_trivializationAt F E (f x₀).proj
  have he : ∀ᶠ y in 𝓝[s] x₀, (f y).proj ∈ (trivializationAt F E (f x₀).proj).baseSet :=
    hb.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt F E (f x₀).proj).open_baseSet.mem_nhds hx₀)
  constructor
  · intro hf
    refine ⟨((Complexification.reCLM F).contDiff.comp_contMDiffWithinAt hf).congr_of_eventuallyEq
      (he.mono fun y hy ↦ by simp [trivializationAt_complexification,
        Trivialization.linearMapAt_apply, hy])
      (by simp [trivializationAt_complexification, Trivialization.linearMapAt_apply, hx₀]),
      ((Complexification.imCLM F).contDiff.comp_contMDiffWithinAt hf).congr_of_eventuallyEq
      (he.mono fun y hy ↦ by simp [trivializationAt_complexification,
        Trivialization.linearMapAt_apply, hy])
      (by simp [trivializationAt_complexification, Trivialization.linearMapAt_apply, hx₀])⟩
  · rintro ⟨hre, him⟩
    refine (((Complexification.equivProd F).symm :
      F × F →L[ℝ] Complexification F).contDiff.comp_contMDiffWithinAt
        (hre.prodMk_space him)).congr_of_eventuallyEq
      (he.mono fun y hy ↦ by
        ext <;> simp [trivializationAt_complexification, Trivialization.linearMapAt_apply, hy])
      (by ext <;> simp [trivializationAt_complexification, Trivialization.linearMapAt_apply, hx₀])

/-- Pointwise version of `contMDiffWithinAt_complexification_totalSpace_iff`. -/
theorem contMDiffAt_complexification_totalSpace_iff
    {f : M → TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x} {x₀ : M} :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, Complexification F)) n f x₀ ↔
      ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n
        (fun y ↦ (⟨(f y).proj, realPart (E (f y).proj) (f y).snd⟩ : TotalSpace F E)) x₀ ∧
      ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n
        (fun y ↦ (⟨(f y).proj, imaginaryPart (E (f y).proj) (f y).snd⟩ : TotalSpace F E)) x₀ := by
  simp_rw [← contMDiffWithinAt_univ, contMDiffWithinAt_complexification_totalSpace_iff]

/-- Global version of `contMDiffWithinAt_complexification_totalSpace_iff`. -/
theorem contMDiff_complexification_totalSpace_iff
    {f : M → TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x} :
    ContMDiff IM (IB.prod 𝓘(ℝ, Complexification F)) n f ↔
      ContMDiff IM (IB.prod 𝓘(ℝ, F)) n
        (fun y ↦ (⟨(f y).proj, realPart (E (f y).proj) (f y).snd⟩ : TotalSpace F E)) ∧
      ContMDiff IM (IB.prod 𝓘(ℝ, F)) n
        (fun y ↦ (⟨(f y).proj, imaginaryPart (E (f y).proj) (f y).snd⟩ : TotalSpace F E)) := by
  simp only [ContMDiff, contMDiffAt_complexification_totalSpace_iff, forall_and]

/-- A section `s : ∀ x, ℂ ⊗[ℝ] E x` is `C^n` if and only if its real and imaginary parts are `C^n`
sections of `E`. -/
theorem contMDiff_complexification_section_iff {s : ∀ x, ℂ ⊗[ℝ] E x} :
    ContMDiff IB (IB.prod 𝓘(ℝ, Complexification F)) n
        (fun x ↦ TotalSpace.mk' (Complexification F) x (s x)) ↔
      ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (T% fun x ↦ realPart (E x) (s x)) ∧
      ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (T% fun x ↦ imaginaryPart (E x) (s x)) :=
  contMDiff_complexification_totalSpace_iff

end RegularityCharacterization

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

end ComplexificationBundle

end TauCeti

/-! ### Global `C^n` sections of the complexified bundle -/

namespace ContMDiffSection

open TauCeti

section ComplexificationSections

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ∞ω)
  (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

/-- Fibrewise real part as an `ℝ`-linear map from `C^n` sections of `fun x ↦ ℂ ⊗[ℝ] E x` to `C^n`
sections of `E`. -/
def realPartLinearMap :
    Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ →ₗ[ℝ] Cₛ^n⟮IB; F, E⟯ where
  toFun σ := ⟨fun x ↦ realPart (E x) (σ x),
    ((contMDiff_complexification_section_iff (F := F)).mp σ.contMDiff).1⟩
  map_add' σ τ := ext fun x ↦ map_add (realPart (E x)) (σ x) (τ x)
  map_smul' r σ := ext fun x ↦ map_smul (realPart (E x)) r (σ x)

/-- Fibrewise imaginary part as an `ℝ`-linear map from `C^n` sections of `fun x ↦ ℂ ⊗[ℝ] E x` to
`C^n` sections of `E`. -/
def imaginaryPartLinearMap :
    Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ →ₗ[ℝ] Cₛ^n⟮IB; F, E⟯ where
  toFun σ := ⟨fun x ↦ imaginaryPart (E x) (σ x),
    ((contMDiff_complexification_section_iff (F := F)).mp σ.contMDiff).2⟩
  map_add' σ τ := ext fun x ↦ map_add (imaginaryPart (E x)) (σ x) (τ x)
  map_smul' r σ := ext fun x ↦ map_smul (imaginaryPart (E x)) r (σ x)

/-- Real inclusion `s ↦ (x ↦ 1 ⊗ₜ s x)` as an `ℝ`-linear map on `C^n` sections. -/
def oneTmulLinearMap :
    Cₛ^n⟮IB; F, E⟯ →ₗ[ℝ] Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ where
  toFun s := ⟨fun x ↦ 1 ⊗ₜ[ℝ] s x, (contMDiff_complexification_section_iff (F := F)).mpr
    ⟨by simpa using s.contMDiff, by simpa using (0 : Cₛ^n⟮IB; F, E⟯).contMDiff⟩⟩
  map_add' s t := ext fun x ↦ TensorProduct.tmul_add 1 (s x) (t x)
  map_smul' r s := ext fun x ↦ TensorProduct.tmul_smul r (1 : ℂ) (s x)

/-- Imaginary inclusion `s ↦ (x ↦ I ⊗ₜ s x)` as an `ℝ`-linear map on `C^n` sections. -/
def ITmulLinearMap :
    Cₛ^n⟮IB; F, E⟯ →ₗ[ℝ] Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ where
  toFun s := ⟨fun x ↦ Complex.I ⊗ₜ[ℝ] s x, (contMDiff_complexification_section_iff (F := F)).mpr
    ⟨by simpa using (0 : Cₛ^n⟮IB; F, E⟯).contMDiff, by simpa using s.contMDiff⟩⟩
  map_add' s t := ext fun x ↦ TensorProduct.tmul_add Complex.I (s x) (t x)
  map_smul' r s := ext fun x ↦ TensorProduct.tmul_smul r Complex.I (s x)

section BasicSimp

variable {IB F n E}

@[simp] theorem realPartLinearMap_apply
    (σ : Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯) (x : B) :
    realPartLinearMap IB F n E σ x = realPart (E x) (σ x) := (rfl)
@[simp] theorem imaginaryPartLinearMap_apply
    (σ : Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯) (x : B) :
    imaginaryPartLinearMap IB F n E σ x = imaginaryPart (E x) (σ x) := (rfl)
@[simp] theorem oneTmulLinearMap_apply (s : Cₛ^n⟮IB; F, E⟯) (x : B) :
    oneTmulLinearMap IB F n E s x = 1 ⊗ₜ[ℝ] s x := (rfl)
@[simp] theorem ITmulLinearMap_apply (s : Cₛ^n⟮IB; F, E⟯) (x : B) :
    ITmulLinearMap IB F n E s x = Complex.I ⊗ₜ[ℝ] s x := (rfl)
theorem I_smul_oneTmulLinearMap (s : Cₛ^n⟮IB; F, E⟯) :
    Complex.I • oneTmulLinearMap IB F n E s = ITmulLinearMap IB F n E s :=
  ext fun x ↦ by simp [TensorProduct.smul_tmul']
@[simp] theorem realPartLinearMap_oneTmulLinearMap (s : Cₛ^n⟮IB; F, E⟯) :
    realPartLinearMap IB F n E (oneTmulLinearMap IB F n E s) = s := ext fun x ↦ by simp
@[simp] theorem realPartLinearMap_ITmulLinearMap (s : Cₛ^n⟮IB; F, E⟯) :
    realPartLinearMap IB F n E (ITmulLinearMap IB F n E s) = 0 := ext fun x ↦ by simp
@[simp] theorem imaginaryPartLinearMap_oneTmulLinearMap (s : Cₛ^n⟮IB; F, E⟯) :
    imaginaryPartLinearMap IB F n E (oneTmulLinearMap IB F n E s) = 0 := ext fun x ↦ by simp
@[simp] theorem imaginaryPartLinearMap_ITmulLinearMap (s : Cₛ^n⟮IB; F, E⟯) :
    imaginaryPartLinearMap IB F n E (ITmulLinearMap IB F n E s) = s := ext fun x ↦ by simp
@[simp] theorem oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap
    (σ : Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯) :
    oneTmulLinearMap IB F n E (realPartLinearMap IB F n E σ) +
      ITmulLinearMap IB F n E (imaginaryPartLinearMap IB F n E σ) = σ :=
  ext fun x ↦ by simp

end BasicSimp

/-- Real-linear isomorphism between `C^n` sections of `fun x ↦ ℂ ⊗[ℝ] E x` and pairs of `C^n`
sections of `E`, given by `(realPartLinearMap, imaginaryPartLinearMap)`. -/
def complexificationEquivProd :
    Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ ≃ₗ[ℝ]
      Cₛ^n⟮IB; F, E⟯ × Cₛ^n⟮IB; F, E⟯ where
  toFun σ := (realPartLinearMap IB F n E σ, imaginaryPartLinearMap IB F n E σ)
  map_add' σ τ := Prod.ext (map_add _ σ τ) (map_add _ σ τ)
  map_smul' r σ := Prod.ext (map_smul _ r σ) (map_smul _ r σ)
  invFun p := oneTmulLinearMap IB F n E p.1 + ITmulLinearMap IB F n E p.2
  left_inv σ := by simp
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)

/-- The canonical `ℂ`-linear isomorphism
`ℂ ⊗[ℝ] Cₛ^n⟮IB; F, E⟯ ≃ₗ[ℂ] Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯` sending `z ⊗ₜ s`
to `x ↦ z ⊗ₜ s x` and decomposing `σ` as `1 ⊗ₜ Re σ + I ⊗ₜ Im σ`. -/
def complexificationEquiv :
    ℂ ⊗[ℝ] Cₛ^n⟮IB; F, E⟯ ≃ₗ[ℂ] Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯ :=
  { (oneTmulLinearMap IB F n E).liftBaseChange ℂ with
    toFun := (oneTmulLinearMap IB F n E).liftBaseChange ℂ
    invFun σ :=
      1 ⊗ₜ[ℝ] realPartLinearMap IB F n E σ + Complex.I ⊗ₜ[ℝ] imaginaryPartLinearMap IB F n E σ
    left_inv u := by
      obtain ⟨s, t, rfl⟩ := exists_one_tmul_add_I_tmul u
      simp [I_smul_oneTmulLinearMap]
    right_inv σ := by simp [I_smul_oneTmulLinearMap] }

variable {IB F n E}

@[simp] theorem complexificationEquivProd_apply
    (σ : Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯) :
    complexificationEquivProd IB F n E σ =
      (realPartLinearMap IB F n E σ, imaginaryPartLinearMap IB F n E σ) := (rfl)

theorem complexificationEquiv_tmul_eq_smul (z : ℂ) (s : Cₛ^n⟮IB; F, E⟯) :
    complexificationEquiv IB F n E (z ⊗ₜ[ℝ] s) = z • oneTmulLinearMap IB F n E s :=
  LinearMap.liftBaseChange_tmul ℂ (oneTmulLinearMap IB F n E) z s

@[simp] theorem complexificationEquiv_symm_apply
    (σ : Cₛ^n⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯) :
    (complexificationEquiv IB F n E).symm σ =
      1 ⊗ₜ[ℝ] realPartLinearMap IB F n E σ +
        Complex.I ⊗ₜ[ℝ] imaginaryPartLinearMap IB F n E σ := (rfl)

end ComplexificationSections

end ContMDiffSection

namespace TauCeti

variable {XB HB B F G : Type*} [NormedAddCommGroup XB] [NormedSpace ℝ XB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ XB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G]
  {W V : B → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace G V)] [FiberBundle G V]
  [∀ x, IsTopologicalAddGroup (V x)]
  {n : ℕ∞ω}

section SmoothExtension

variable [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [VectorBundle ℂ G V]
  [∀ x, ContinuousConstSMul ℂ (V x)]

end SmoothExtension

end TauCeti

end
