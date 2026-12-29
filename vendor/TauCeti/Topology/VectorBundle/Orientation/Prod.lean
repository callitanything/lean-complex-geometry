/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Orientation/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.LinearAlgebra.Orientation.Prod
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Basic

/-!
# Direct sums of oriented vector bundles

The orientation of a direct sum places the first factor before the second. The product map
from the fibre product of the two orientation covers to the orientation cover of the direct
sum is an open quotient map. Its fibres identify precisely simultaneous reversal of both
orientations.
Both signs are retained in rank zero.

The fibrewise construction and its transport law are supplied by `Orientation.prod` and
`Orientation.map_prod`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9.
-/

public section
noncomputable section

open Bundle Filter Module Set
open scoped Topology

variable {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] {m n : ℕ}

namespace Bundle.Trivialization

/-- Reading a product orientation in a product trivialization reads each factor orientation
in its corresponding factor trivialization. -/
theorem mapOrientation_prod (e₁ : Trivialization F₁ (π F₁ E₁)) [e₁.IsLinear ℝ]
    (e₂ : Trivialization F₂ (π F₂ E₂)) [e₂.IsLinear ℝ] {b : B}
    (hb₁ : b ∈ e₁.baseSet) (hb₂ : b ∈ e₂.baseSet)
    (o₁ : Orientation ℝ (E₁ b) (Fin m)) (o₂ : Orientation ℝ (E₂ b) (Fin n))
    (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n) :
    letI := VectorBundle.finiteDimensional ℝ F₁ E₁ b
    letI := VectorBundle.finiteDimensional ℝ F₂ E₂ b
    (e₁.prod e₂).mapOrientation (Fin (m + n))
      (by simpa only [prod_baseSet, mem_inter_iff] using And.intro hb₁ hb₂)
      (Orientation.prod o₁ o₂ ((VectorBundle.finrank_eq ℝ F₁ E₁ b).trans hm)
        ((VectorBundle.finrank_eq ℝ F₂ E₂ b).trans hn)) =
      Orientation.prod (e₁.mapOrientation (Fin m) hb₁ o₁)
        (e₂.mapOrientation (Fin n) hb₂ o₂) hm hn := by
  let := VectorBundle.finiteDimensional ℝ F₁ E₁ b
  let := VectorBundle.finiteDimensional ℝ F₂ E₂ b
  have hb : b ∈ (e₁.prod e₂).baseSet := by
    simpa only [prod_baseSet, mem_inter_iff] using And.intro hb₁ hb₂
  have he : (e₁.prod e₂).linearEquivAt ℝ b hb =
      (e₁.linearEquivAt ℝ b hb₁).prodCongr (e₂.linearEquivAt ℝ b hb₂) := by
    exact congrArg ContinuousLinearEquiv.toLinearEquiv (continuousLinearEquivAt_prod (𝕜 := ℝ) hb)
  simp only [mapOrientation_apply, he, Orientation.map_prod]

end Bundle.Trivialization

namespace TauCeti.VectorBundleOrientation

/-- The orientation of the fibrewise direct sum, ordered with `E₁` before `E₂`. -/
def prod (o₁ : VectorBundleOrientation F₁ E₁ (Fin m))
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin n))
    (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n) :
    VectorBundleOrientation (F₁ × F₂) (E₁ ×ᵇ E₂) (Fin (m + n)) := by
  letI := fun b ↦ VectorBundle.finiteDimensional ℝ F₁ E₁ b
  letI := fun b ↦ VectorBundle.finiteDimensional ℝ F₂ E₂ b
  exact ofEventually (by simp [Module.finrank_prod, hm, hn])
    (fun b ↦ Orientation.prod (o₁ b) (o₂ b)
      ((VectorBundle.finrank_eq ℝ F₁ E₁ b).trans hm)
      ((VectorBundle.finrank_eq ℝ F₂ E₂ b).trans hn))
    (fun b ↦ (trivializationAt F₁ E₁ b).prod (trivializationAt F₂ E₂ b))
    (fun b ↦ ⟨FiberBundle.mem_baseSet_trivializationAt' b,
      FiberBundle.mem_baseSet_trivializationAt' b⟩)
    (fun b ↦ by
      filter_upwards [o₁.eventually_mapOrientation_eq' b, o₂.eventually_mapOrientation_eq' b]
        with x hx₁ hx₂ hx
      have hxmem : x ∈ (trivializationAt F₁ E₁ b).baseSet ∧
          x ∈ (trivializationAt F₂ E₂ b).baseSet := by
        simpa only [Trivialization.prod_baseSet, mem_inter_iff] using hx
      rw [Trivialization.mapOrientation_prod _ _ hxmem.1 hxmem.2 _ _ hm hn,
        Trivialization.mapOrientation_prod _ _
          (FiberBundle.mem_baseSet_trivializationAt' b)
          (FiberBundle.mem_baseSet_trivializationAt' b) _ _ hm hn]
      exact congrArg₂ (fun a c ↦ Orientation.prod a c hm hn) (hx₁ hxmem.1) (hx₂ hxmem.2))

@[simp]
theorem prod_apply (o₁ : VectorBundleOrientation F₁ E₁ (Fin m))
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin n))
    (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n) (b : B) :
    letI := VectorBundle.finiteDimensional ℝ F₁ E₁ b
    letI := VectorBundle.finiteDimensional ℝ F₂ E₂ b
    prod o₁ o₂ hm hn b = Orientation.prod (o₁ b) (o₂ b)
      ((VectorBundle.finrank_eq ℝ F₁ E₁ b).trans hm)
      ((VectorBundle.finrank_eq ℝ F₂ E₂ b).trans hn) :=
  by
    unfold prod
    exact congrFun (coe_ofEventually _ _ _ _ _) b

end TauCeti.VectorBundleOrientation

namespace TauCeti.VectorBundleOrientationCover

end TauCeti.VectorBundleOrientationCover
