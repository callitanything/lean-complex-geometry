/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/SmoothEmbedding/NormalSpace/VectorBundle/Representative.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.LocallyCompact

/-!
# Smooth tangential corrections along an embedding

Let `f : M → N` be an embedding, `b` a smooth family of bilinear forms on the ambient tangent
spaces and `a` a smooth family of invertible bilinear forms on the tangent spaces of `M`. For an
ambient tangent vector `v` at `f x`, the tangent vector `u = (a x)⁻¹ (b(v, df_x ·))` of `M` is
the one whose `a`-pairings reproduce the `b`-pairings of `v` with the tangent space, and
`v - df_x u` is the corresponding correction of `v` by a tangent vector. This file shows that
the tangent vector `u` depends `C^m` on `v` in the pulled-back ambient tangent bundle for a `C^n`
embedding with `m + 1 ≤ n` (`TauCeti.SmoothEmbedding.contMDiff_inverse_comp_mfderiv`), and hence
so does the correction (`TauCeti.SmoothEmbedding.contMDiff_of_eq_sub_mfderiv_inverse`).

With `b` the ambient Riemannian metric and `a` the induced metric, `v - df_x u` is the orthogonal
representative of the normal class of `v`; with `b` a nondegenerate two-form and `a` its pullback
to a symplectic submanifold, it is the symplectic representative. A family of representatives
that is smooth on ambient tangent vectors descends to the intrinsic normal bundle
(`TauCeti.SmoothEmbedding.contMDiff_normalBundle_of_contMDiff_normalClass`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
-/

public noncomputable section

open Bundle Manifold Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n m : ℕ∞ω} [IsManifold I (m + 1) M] [IsManifold J (m + 1) N]

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- **Smooth descent of representatives.** A family of maps `r x` from the normal spaces to the
ambient tangent spaces is `C^m` on the intrinsic normal bundle as soon as its values on normal
classes of ambient tangent vectors are `C^m` on the pulled-back ambient tangent bundle. -/
theorem contMDiff_normalBundle_of_contMDiff_normalClass (f : SmoothEmbedding I J n M N)
    (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (r : (x : M) → f.isImmersion.NormalSpace x hn → TangentSpace J (f x))
    (hr : ContMDiff (I.prod 𝓘(ℝ, V)) (J.prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨f p.proj, r p.proj (f.isImmersion.normalClass p.proj hn p.snd)⟩ : TangentBundle J N))) :
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiff (I.prod 𝓘(ℝ, P)) (J.prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        (⟨f p.proj, r p.proj p.snd⟩ : TangentBundle J N)) := by
  let := f.normalSpaceFiberBundle hn hdim
  rw [f.contMDiff_normalBundle_iff hn hm hdim]
  convert hr using 1
  funext p
  rw [Function.comp_apply, normalQuotientMap_apply]

end TauCeti.SmoothEmbedding
