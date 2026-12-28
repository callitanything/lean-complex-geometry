/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Analytic/Inverse.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The analytic inverse and implicit function theorems

Let `f : E → F` be analytic at `a`, with `E` complete, and suppose its derivative at `a` is a
continuous linear equivalence. Then `f` restricts to an `OpenPartialHomeomorph` around `a` which
is analytic on its source and whose inverse is analytic on its whole target
(`AnalyticAt.exists_openPartialHomeomorph`). Mathlib's `OpenPartialHomeomorph.analyticAt_symm`
gives analyticity of an inverse at one point where the derivative is known to be invertible.
Invertibility at the base point alone suffices here because it persists throughout the source of
the inverse function theorem's homeomorphism
(`HasStrictFDerivAt.isInvertible_of_mem_toOpenPartialHomeomorph_source`).

Applying the inverse function theorem to `(w, z) ↦ (f (w, z), w)` gives the analytic implicit
function theorem: the implicit functions of Mathlib's `ImplicitFunctionData` and
`HasStrictFDerivAt.implicitFunctionOfProdDomain` are analytic when the defining equation is. For
a scalar equation `f (w, z) = 0` with `∂f/∂z ≠ 0` this is the implicit root theorem: near a
simple zero, the zeros of `f` form the graph of an analytic function of `w`
(`AnalyticAt.exists_analyticAt_eventually_eq_zero_iff`).

Everything holds over an arbitrary nontrivially normed field `𝕜`, in particular over `ℝ` and
`ℂ`; the implicit root theorem asks `𝕜` to be complete.

## Main results

* `HasStrictFDerivAt.analyticOnNhd_toOpenPartialHomeomorph_symm`: the local inverse built by the
  inverse function theorem is analytic on its target wherever `f` is analytic on its source.
* `HasStrictFDerivAt.analyticAt_localInverse`: the local inverse is analytic at `f a`.
* `AnalyticAt.exists_openPartialHomeomorph`: the **analytic inverse function theorem**.
* `ImplicitFunctionData.analyticAt_implicitFunction` and
  `HasStrictFDerivAt.analyticAt_implicitFunctionOfProdDomain`: the **analytic implicit function
  theorem**.
* `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff`: the **analytic implicit root theorem**.

## References

* S. G. Krantz, H. R. Parks, *A Primer of Real Analytic Functions*, second edition, Birkhäuser
  (2002), Chapter 2 (the real analytic inverse and implicit function theorems).
* R. C. Gunning, H. Rossi, *Analytic Functions of Several Complex Variables*, Prentice-Hall
  (1965), Chapter I (the holomorphic inverse and implicit function theorems).
-/

public section

open Filter Set
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace HasStrictFDerivAt

variable {f : E → F} {L : E ≃L[𝕜] F} {a : E}

/-- The local inverse built by the inverse function theorem is analytic at every point `y` of its
target at whose preimage `f` is analytic. Invertibility of the derivative is assumed only at the
base point `a`. -/
theorem analyticAt_toOpenPartialHomeomorph_symm (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a)
    {y : F} (hy : y ∈ (hf.toOpenPartialHomeomorph f).target)
    (hfy : AnalyticAt 𝕜 f ((hf.toOpenPartialHomeomorph f).symm y)) :
    AnalyticAt 𝕜 (hf.toOpenPartialHomeomorph f).symm y := by
  set Θ := hf.toOpenPartialHomeomorph f
  have hΘ : ⇑Θ = f := hf.toOpenPartialHomeomorph_coe
  obtain ⟨A, hA⟩ := hf.isInvertible_of_mem_toOpenPartialHomeomorph_source (Θ.map_target hy)
    hfy.differentiableAt.hasFDerivAt
  rw [← hΘ] at hfy hA
  exact Θ.analyticAt_symm hy hfy hA.symm

end HasStrictFDerivAt

/-- **The analytic inverse function theorem.** A map analytic at `a`, whose derivative at `a` is a
continuous linear equivalence, coincides with an `OpenPartialHomeomorph` whose source is a
neighbourhood of `a` inside any prescribed neighbourhood `s`, which is analytic on its source, and
whose inverse is analytic on its target. -/
theorem AnalyticAt.exists_openPartialHomeomorph {f : E → F} {a : E} (hf : AnalyticAt 𝕜 f a)
    {L : E ≃L[𝕜] F} (hL : fderiv 𝕜 f a = L) {s : Set E} (hs : s ∈ 𝓝 a) :
    ∃ Θ : OpenPartialHomeomorph E F, ⇑Θ = f ∧ a ∈ Θ.source ∧ Θ.source ⊆ s ∧
      AnalyticOnNhd 𝕜 f Θ.source ∧ AnalyticOnNhd 𝕜 Θ.symm Θ.target := by
  have hstrict : HasStrictFDerivAt f (L : E →L[𝕜] F) a := hL ▸ hf.hasStrictFDerivAt
  -- `F` is complete, being isomorphic to `E`
  have : CompleteSpace F :=
    ContinuousLinearMap.completeSpace_of_isInvertible
      (ContinuousLinearMap.isInvertible_equiv (f := L.symm))
  -- restrict to the open set of points of `interior s` at which `f` is analytic
  have ht : IsOpen (interior s ∩ {x | AnalyticAt 𝕜 f x}) :=
    isOpen_interior.inter (isOpen_analyticAt 𝕜 f)
  set Θ := (hstrict.toOpenPartialHomeomorph f).restrOpen _ ht
  have hsource : Θ.source ⊆ interior s ∩ {x | AnalyticAt 𝕜 f x} := inter_subset_right
  refine ⟨Θ, rfl,
    ⟨hstrict.mem_toOpenPartialHomeomorph_source, mem_interior_iff_mem_nhds.2 hs, hf⟩,
    hsource.trans (inter_subset_left.trans interior_subset), fun x hx ↦ (hsource hx).2,
    fun y hy ↦ hstrict.analyticAt_toOpenPartialHomeomorph_symm hy.1 (hsource (Θ.map_target hy)).2⟩

namespace ImplicitFunctionData

variable [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

end ImplicitFunctionData

namespace HasStrictFDerivAt

variable [CompleteSpace F] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [CompleteSpace E₁] {f : E₁ × E → F} {f'u : E₁ × E →L[𝕜] F} {u : E₁ × E}

end HasStrictFDerivAt
