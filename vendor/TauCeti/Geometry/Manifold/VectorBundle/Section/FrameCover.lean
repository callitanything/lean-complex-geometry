/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/FrameCover.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Independence of the frame cover for the native section topology

The compact derivative topology on native sections is independent of the covering smooth
frame system. Changes of frame act by the actual smooth transition matrix, including its
higher derivatives. Open-cover locality is taken in the existing weak Whitney topology.
Pullback along a smooth map (for the pulled-back frames), restriction to an open subset and
multiplication by a smooth scalar function are continuous
(`ContMDiffSection.continuous_pullback_frameTopology`,
`ContMDiffSection.continuous_restrict_frameTopology`,
`ContMDiffSection.continuous_smul_function_frameTopology`). The trivialization atlas of a
bundle is always a covering frame system (`ContMDiffSection.exists_covering_frames`).
-/

public noncomputable section

open Bundle Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
  {U : Opens M} (hU : (U : Set M) ⊆ e.baseSet) (hU' : (U : Set M) ⊆ e'.baseSet)

end Bundle.Trivialization


namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  [LocallyCompactSpace E]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- Coefficients in any smooth frame depend continuously on sections in a covering frame
topology. The comparison uses the actual transition multiplier on each overlap. -/
theorem continuous_frameCoordinates_of_cover (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (e' : Trivialization F (π F V)) [MemTrivializationAtlas e']
    (U' : Opens M) (hU' : (U' : Set M) ⊆ e'.baseSet) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous (e'.frameCoordinates (I := I) (n := n) hU') := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let W (i : ι) : Opens U' := Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ (U i)
  have hW : ∀ x : U', ∃ i, x ∈ W i := fun x ↦ hcover x
  apply ContMDiffMap.continuous_of_forall_continuous_restrict W hW
  intro i
  let j : C^n⟮I, W i; I, U i⟯ :=
    ⟨fun x ↦ ⟨((x : U') : M), x.property⟩,
      (TauCeti.ContMDiff.subtypeVal_comp_iff (U i) _).mp (by
        -- The target-subtype criterion leaves composition through two inclusions. Normalize
        -- their nested subtype coercions, which are bundled by different open carriers.
        change ContMDiff I I n (fun x : W i ↦ ((x : U') : M))
        exact (contMDiff_subtypeVal (U := U')).comp
          (contMDiff_subtypeVal (U := W i)))⟩
  let A : C^n⟮I, W i; 𝓘(𝕜, F →L[𝕜] F), F →L[𝕜] F⟯ :=
    ⟨fun x ↦ ((e i).coordChangeL 𝕜 e' ((x : U') : M) : F →L[𝕜] F), fun x ↦
      (contMDiffAt_coordChangeL (e := e i) (e' := e')
        (hU i x.property) (hU' (x : U').property)).comp x
          (contMDiff_subtypeVal.comp contMDiff_subtypeVal).contMDiffAt⟩
  have hc : Continuous (fun s : Cₛ^n⟮I; F, V⟯ ↦
      ((e i).frameCoordinates (hU i) s).comp j) :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((continuous_frameCoordinates e U hU i).prodMk continuous_const)
  have h := (ContMDiffMap.continuous_clmApplyLinearMap A).comp hc
  convert h using 1
  funext s
  ext x
  simp only [Function.comp_apply, ContMDiffMap.restrict_apply,
    ContMDiffMap.clmApplyLinearMap_apply, ContMDiffMap.comp_apply,
    Bundle.Trivialization.frameCoordinates_apply]
  exact (((e i).coordChangeL_apply (R := 𝕜) e'
    ⟨hU i x.property, hU' (x : U').property⟩) ((e i) ⟨((x : U') : M), s x⟩).2).trans
      (congrArg (fun v ↦ (e' ⟨((x : U') : M), v⟩).2)
        ((e i).symm_apply_apply_mk (hU i x.property) (s ((x : U') : M)))) |>.symm

/-- A covering frame system induces a finer topology than any other specified frame system. -/
theorem frameTopology_le_of_cover (hcover : ∀ x : M, ∃ i, x ∈ U i)
    {κ : Type*} (e' : κ → Trivialization F (π F V))
    [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet) :
    frameTopology (I := I) (n := n) e U hU ≤ frameTopology (I := I) (n := n) e' U' hU' := by
  apply continuous_id_iff_le.mp
  let _ := frameTopology (I := I) (n := n) e U hU
  apply (continuous_frameTopology_iff_frameCoordinates e' U' hU').mpr
  intro j
  exact continuous_frameCoordinates_of_cover e U hU hcover (e' j) (U' j) (hU' j)

/-- The existing compact derivative topology on sections is independent of any choice of
covering smooth frames. This includes empty bases and empty covering index types. -/
theorem frameTopology_eq_of_covers (hcover : ∀ x : M, ∃ i, x ∈ U i)
    {κ : Type*} (e' : κ → Trivialization F (π F V))
    [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hcover' : ∀ x : M, ∃ j, x ∈ U' j) :
    frameTopology (I := I) (n := n) e U hU = frameTopology (I := I) (n := n) e' U' hU' :=
  le_antisymm (frameTopology_le_of_cover e U hU hcover e' U' hU')
    (frameTopology_le_of_cover e' U' hU' hcover' e U hU)

omit [LocallyCompactSpace E] in
/-- Multiplication of sections by a fixed smooth scalar function is continuous for the frame
topology. In each frame it multiplies the coefficients by the restricted function. -/
theorem continuous_smul_function_frameTopology (f : C^n⟮I, M; 𝕜⟯) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous (fun s : Cₛ^n⟮I; F, V⟯ ↦ f • s) := by
  let A (i : ι) : C^n⟮I, U i; 𝓘(𝕜, F →L[𝕜] F), F →L[𝕜] F⟯ :=
    ⟨fun x ↦ f x • ContinuousLinearMap.id 𝕜 F,
      (f.contMDiff.comp contMDiff_subtypeVal).smul contMDiff_const⟩
  refine continuous_frameTopology_of_frameCoordinates_eq_clmApplyLinearMap e U hU e hU A
    fun i s ↦ ContMDiffMap.ext fun x ↦ ?_
  rw [ContMDiffMap.clmApplyLinearMap_apply]
  simp [A, ← (e i).continuousLinearMapAt_apply_of_mem 𝕜 (hU i x.property)]

end ContMDiffSection
