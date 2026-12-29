/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Complexification.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.Algebra.Module.Complexification
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Smul

/-!
# Complexification of topological real vector bundles

For any real vector bundle `E : B → Type*` with model fibre `F` whose complexified fibres
`ℂ ⊗[ℝ] E x` carry `TauCeti.IsComplexificationTopology (E x)` (supplied in scope
`TauCeti.Complexification` by `TauCeti.complexificationTopology`), we build the complexified vector
bundle `fun x ↦ ℂ ⊗[ℝ] E x` with Taylor-normed model fibre `TauCeti.Complexification F` (adapting
`Mathlib.Topology.VectorBundle.Hom` by Heather Macbeth and Floris van Doorn), prove
`TauCeti.continuousWithinAt_complexification_totalSpace_iff`, establish `inCoordinates` formulas and
Hom-bundle continuity for `realPartCLM`, `imaginaryPartCLM`, `oneTmulCLM`, `ITmulCLM`,
`tmulConjCLE`, `tmulConjCLM`, and `complexificationEquivProd`, and construct
`TauCeti.tmulConjHomeomorph` and `TauCeti.complexificationTotalSpaceHomeomorphProd`.

General scalar restriction (`VectorBundle.restrictScalars`, `VectorBundle.ofLinear`) and
multiplication by `Complex.I` on complex vector bundles (`VectorBundle.ofMapISmul`,
`TauCeti.smulIHomeomorph`, `TauCeti.continuous_smulIEquiv_bundle`) live in
`TauCeti.Topology.VectorBundle.RestrictScalars` and `TauCeti.Topology.VectorBundle.Complex.SmulI`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 and §2.6.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §10.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set Topology
open scoped TensorProduct

/-! ### Pretrivializations of the complexified vector bundle `fun x ↦ ℂ ⊗[ℝ] E x` -/

namespace Bundle.Pretrivialization

open TauCeti

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A real-linear trivialization `e` of `E` induces a pretrivialization of the complexified bundle
`fun x ↦ ℂ ⊗[ℝ] E x` with model fibre `TauCeti.Complexification F`. -/
def complexification (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    Pretrivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x) where
  toFun p := ⟨p.proj, ⟨e.linearMapAt ℝ p.proj (realPart (E p.proj) p.snd),
    e.linearMapAt ℝ p.proj (imaginaryPart (E p.proj) p.snd)⟩⟩
  invFun p := ⟨p.1, 1 ⊗ₜ[ℝ] e.symm p.1 p.2.re + Complex.I ⊗ₜ[ℝ] e.symm p.1 p.2.im⟩
  source := TotalSpace.proj ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := fun ⟨_, _⟩ hx ↦ by
    simp only [e.symm_linearMapAt hx, one_tmul_realPart_add_I_tmul_imaginaryPart]
  right_inv' := fun ⟨_, _⟩ ⟨hx, _⟩ ↦ by
    simp only [Prod.mk_right_inj]; ext <;> simp [e.coe_linearMapAt_of_mem hx, e.apply_mk_symm hx]
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable {e : Trivialization F (π F E)} [e.IsLinear ℝ]

instance complexification_isLinear (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    (complexification e).IsLinear ℂ where
  linear x _ :=
    { map_add u v := by ext <;> simp [complexification, Pretrivialization.toFun']
      map_smul c u := by
        ext <;> simp [complexification, Pretrivialization.toFun', realPart_smul,
          imaginaryPart_smul, add_comm] }

theorem complexification_apply (p : TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x) :
    complexification e p = (p.proj, ⟨e.linearMapAt ℝ p.proj (realPart (E p.proj) p.snd),
      e.linearMapAt ℝ p.proj (imaginaryPart (E p.proj) p.snd)⟩) := (rfl)

theorem complexification_symm_apply {b : B} (hb : b ∈ e.baseSet) (z : Complexification F) :
    (complexification e).symm b z = 1 ⊗ₜ[ℝ] e.symm b z.re + Complex.I ⊗ₜ[ℝ] e.symm b z.im := by
  rw [Pretrivialization.symm_apply _ hb]; rfl

end Bundle.Pretrivialization

/-! ### The complexified vector bundle -/

namespace TauCeti

open Pretrivialization

section VectorBundle

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

/-- The `VectorPrebundle` structure over `ℂ` on `fun x ↦ ℂ ⊗[ℝ] E x` with Taylor-normed model fibre
`TauCeti.Complexification F`. -/
def complexificationVectorPrebundle :
    VectorPrebundle ℂ (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x where
  pretrivializationAtlas :=
    {e' | ∃ (e : Trivialization F (π F E)) (_ : MemTrivializationAtlas e),
      e' = Pretrivialization.complexification e}
  pretrivialization_linear' := by rintro _ ⟨e, he, rfl⟩; infer_instance
  pretrivializationAt x := Pretrivialization.complexification (trivializationAt F E x)
  mem_base_pretrivializationAt x := mem_baseSet_trivializationAt F E x
  pretrivialization_mem_atlas x := ⟨trivializationAt F E x, inferInstance, rfl⟩
  exists_coordChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine ⟨fun b ↦ (e.coordChangeL ℝ e' b : F →L[ℝ] F).complexify,
      ((ContinuousLinearMap.complexifyₗᵢ F F).continuous.comp_continuousOn
        (continuousOn_coordChange ℝ e e')).congr fun _ _ ↦ by ext z <;> simp,
      fun b hb z ↦ ?_⟩
    ext <;> simp [complexification_apply, complexification_symm_apply hb.1,
      e'.coe_linearMapAt_of_mem hb.2, Trivialization.coordChangeL_apply e e' hb]
  totalSpaceMk_isInducing b := by
    simp only [Function.comp_def, complexification_apply, isInducing_const_prod]
    let hb := mem_baseSet_trivializationAt F E b
    let L : E b ≃L[ℝ] F := (trivializationAt F E b).continuousLinearEquivAt ℝ b hb
    let Φ : ℂ ⊗[ℝ] E b ≃L[ℝ] Complexification F :=
      (complexificationEquivProd (E b)).trans
        ((L.prodCongr L).trans (Complexification.equivProd F).symm)
    suffices (fun u ↦ (⟨(trivializationAt F E b).linearMapAt ℝ b (realPart (E b) u),
        (trivializationAt F E b).linearMapAt ℝ b (imaginaryPart (E b) u)⟩ : Complexification F)) =
        ⇑Φ from this ▸ Φ.toHomeomorph.isInducing
    funext u; refine Complexification.ext ?_ ?_ <;>
      simp [Φ, L, (trivializationAt F E b).coe_linearMapAt_of_mem hb]

/-- Topology on the total space of the complexification `fun x ↦ ℂ ⊗[ℝ] E x`. -/
instance instTopologicalSpaceTotalSpaceComplexification :
    TopologicalSpace (TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x) :=
  (complexificationVectorPrebundle F E).totalSpaceTopology

/-- Fibre bundle structure on the complexification `fun x ↦ ℂ ⊗[ℝ] E x`. -/
instance instFiberBundleComplexification :
    FiberBundle (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x :=
  (complexificationVectorPrebundle F E).toFiberBundle

/-- Complex vector bundle structure on the complexification `fun x ↦ ℂ ⊗[ℝ] E x`. -/
instance instVectorBundleComplexComplexification :
    VectorBundle ℂ (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x :=
  (complexificationVectorPrebundle F E).toVectorBundle

/-- Compatible real vector bundle structure on `fun x ↦ ℂ ⊗[ℝ] E x` sharing the same atlas. -/
instance instVectorBundleRealComplexification :
    VectorBundle ℝ (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x :=
  VectorBundle.restrictScalars ℝ ℂ (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x

end VectorBundle

end TauCeti

/-! ### Induced trivializations and coordinate formulas for `fun x ↦ ℂ ⊗[ℝ] E x` -/

namespace Bundle.Trivialization

open TauCeti

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  (e : Trivialization F (π F E)) [he : MemTrivializationAtlas e]

/-- The trivialization of `fun x ↦ ℂ ⊗[ℝ] E x` induced by an atlas trivialization `e` of `E`,
with base set `e.baseSet`. -/
def complexification :
    Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x) :=
  VectorPrebundle.trivializationOfMemPretrivializationAtlas
    (complexificationVectorPrebundle F E) ⟨e, he, rfl⟩

instance memTrivializationAtlas_complexification : MemTrivializationAtlas e.complexification :=
  ⟨⟨_, ⟨e, he, rfl⟩, rfl⟩⟩

@[simp] theorem baseSet_complexification : e.complexification.baseSet = e.baseSet := (rfl)

@[simp] theorem complexification_apply_re
    (p : TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x) :
    (e.complexification p).2.re = e.linearMapAt ℝ p.proj (realPart (E p.proj) p.snd) := (rfl)

@[simp] theorem complexification_apply_im
    (p : TotalSpace (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x) :
    (e.complexification p).2.im = e.linearMapAt ℝ p.proj (imaginaryPart (E p.proj) p.snd) := (rfl)

theorem complexification_symm_apply {b : B} (hb : b ∈ e.baseSet) (z : Complexification F) :
    e.complexification.symm b z = 1 ⊗ₜ[ℝ] e.symm b z.re + Complex.I ⊗ₜ[ℝ] e.symm b z.im :=
  Pretrivialization.complexification_symm_apply hb z

@[simp] theorem coordChangeL_complexification (e' : Trivialization F (π F E))
    [MemTrivializationAtlas e'] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) :
    (e.complexification.coordChangeL ℂ e'.complexification b :
      Complexification F →L[ℂ] Complexification F) =
      (e.coordChangeL ℝ e' b : F →L[ℝ] F).complexify := by
  ext z <;> simp [Trivialization.coordChangeL_apply e.complexification e'.complexification hb,
    complexification_symm_apply e hb.1, e'.coe_linearMapAt_of_mem hb.2,
    Trivialization.coordChangeL_apply e e' hb]

@[simp] theorem coordChangeL_real_complexification (e' : Trivialization F (π F E))
    [MemTrivializationAtlas e'] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) :
    (e.complexification.coordChangeL ℝ e'.complexification b :
      Complexification F →L[ℝ] Complexification F) =
      ((e.coordChangeL ℝ e' b : F →L[ℝ] F).complexify).restrictScalars ℝ := by
  rw [← Trivialization.restrictScalars_coordChangeL ℝ ℂ e.complexification e'.complexification,
    coordChangeL_complexification e e' hb]

end Bundle.Trivialization

namespace TauCeti

section TrivializationAtAndMorphisms

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

/-- A trivialization of `fun x ↦ ℂ ⊗[ℝ] E x` belongs to the trivialization atlas if and only if
it is `e.complexification` for some atlas trivialization `e` of `E`. -/
theorem mem_trivializationAtlas_complexification_iff
    {e' : Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] E x)} :
    MemTrivializationAtlas e' ↔
      ∃ (e : Trivialization F (π F E)) (he : MemTrivializationAtlas e),
        e' = e.complexification (he := he) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, ⟨e, he, rfl⟩, rfl⟩⟩; exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩; exact Trivialization.memTrivializationAtlas_complexification e (he := he)

/-- The preferred trivialization of `fun x ↦ ℂ ⊗[ℝ] E x` at `x₀` is
`(trivializationAt F E x₀).complexification`. -/
theorem trivializationAt_complexification (x₀ : B) :
    trivializationAt (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) x₀ =
      (trivializationAt F E x₀).complexification := (rfl)

/-! #### Continuity characterization and total-space homeomorphisms -/

/-! #### Preferred-frame coordinate expressions and continuous Hom-bundle sections -/

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

end TrivializationAtAndMorphisms

end TauCeti

end
