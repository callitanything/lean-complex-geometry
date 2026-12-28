/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Riemannian/Dual.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Regularity of metric dual covectors

Lowering a vector-bundle section with a regular metric preserves its regularity, including
for sections along a varying base map. This is the covector-valued version of Mathlib's
`ContMDiffWithinAt.inner_bundle`. The metric itself is a regular section of the Hom bundle
to the continuous dual. In finite rank its inverse is a regular Hom-bundle section as well.
Lowering a finite family of sections at once gives a regular bundle map to a trivial bundle, and
contracting with a single regular section, `v ↦ ⟪σ x, v⟫`, is a regular bundle map to the trivial
line bundle.
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {b : P → M} {σ : ∀ p, V (b p)} {s : Set P} {p : P}

/-- Metric duality preserves regularity along an arbitrary base map. -/
theorem ContMDiffWithinAt.innerSL_bundle {n : ℕ∞ω}
    [h : IsContMDiffRiemannianBundle I n F V]
    (hσ : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F)) n
      (fun q ↦ TotalSpace.mk' F (b q) (σ q)) s p) :
    ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun x ↦ V x →L[ℝ] ℝ) (b q) (innerSL ℝ (σ q))) s p := by
  obtain ⟨g, hg, heq⟩ := h.exists_contMDiff
  have hb : ContMDiffWithinAt IP I n b s p :=
    (contMDiffWithinAt_totalSpace_iff.mp hσ).1
  have hgb : ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) (b q) (g (b q))) s p := by
    simpa only [Function.comp_def] using hg.contMDiffAt.comp_contMDiffWithinAt p hb
  have hd := hgb.clm_bundle_apply (F₂ := F →L[ℝ] ℝ)
    (E₂ := fun x ↦ V x →L[ℝ] ℝ) hσ
  have hdual (x : M) (v : V x) : g x v = innerSL ℝ v := by
    ext w
    exact (heq x v w).symm
  simpa only [hdual] using hd

namespace TauCeti

end TauCeti

end Regularity
