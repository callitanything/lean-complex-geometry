/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Riemannian/Hermitian.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Support
import TauCeti.Topology.VectorBundle.Smul

/-!
# Continuous Hermitian metrics on vector bundles

Mathlib's `IsContinuousRiemannianBundle` asks for real inner products on the fibres depending
continuously on the base point, so it does not apply to complex vector bundles with Hermitian
fibre metrics. This file records the continuity of a fibre metric over any `RCLike` field `𝕜`
through its norm: `TauCeti.ContinuousFiberNorm F E` asks that the fibre norm be continuous on
the total space. By polarization, the inner product of two continuous maps into the fibres of a
vector bundle over `𝕜` with such a norm is then continuous
(`ContinuousWithinAt.inner_bundle_of_continuousFiberNorm`), as it is for Mathlib's continuous
Riemannian bundles. A continuous Riemannian bundle has a continuous fibre norm, so the real case
is an instance of this class; so is every trivial bundle, whose fibre is any normed space, in
particular a complex inner product space. The class passes to pullback bundles.

This is the continuity hypothesis under which the Gram–Schmidt process is continuous in
`TauCeti.Topology.VectorBundle.GramSchmidt`, and under which the orthonormal frame bundle over
`𝕜` is locally trivial; for `𝕜 = ℂ` the latter is the unitary frame bundle of a Hermitian
vector bundle.

## Main definitions

* `TauCeti.ContinuousFiberNorm F E`: the fibre norm is continuous on the total space.
* `TauCeti.bundleToDual F E 𝕜 b`: for a complete model fibre `F`, the Riesz isometric
  isomorphism `E_b ≃ E_b*`, `v ↦ ⟪v, ·⟫`.

## Main results

* `ContinuousWithinAt.norm_bundle_of_continuousFiberNorm`: the fibre norm of a continuous map
  into the fibres is continuous, with `ContinuousAt`, `ContinuousOn` and `Continuous` versions.
* `ContinuousWithinAt.normalize_bundle_of_continuousFiberNorm`: normalizing a continuous map into
  the fibres to unit length, `v ↦ ‖v‖⁻¹ • v`, keeps it continuous where it does not vanish, with
  `ContinuousAt`, `ContinuousOn` and `Continuous` versions. For instance a nowhere vanishing
  continuous vector field normalizes to a continuous field of unit vectors.
* `ContinuousWithinAt.inner_bundle_of_continuousFiberNorm`: inner products of continuous maps into
  the fibres are continuous, with `ContinuousAt`, `ContinuousOn` and `Continuous` versions.
* `Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact`: with a finite-dimensional
  model fibre, the fibre norms are uniformly comparable to the norm of the model fibre over each
  compact subset of the base set of a linear trivialization.
* `Bundle.Trivialization.exists_norm_mul_norm_continuousLinearMapAt_le`: over a linear
  trivialization, a continuous linear map of the coordinates, cut off by a continuous compactly
  supported function, is bounded by a constant times the fibre norm.
* `Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm`: the local version of the lower
  bound, near each point of the base set, with no compactness assumption.
* `TauCeti.continuous_bundleToDual`: for a finite-dimensional model fibre and a continuous fibre
  norm, the fibrewise Riesz isomorphism is continuous from the total space of `E` to that of its
  dual bundle.
-/

public section

open Bundle Filter Set
open scoped Topology InnerProductSpace

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

namespace TauCeti

variable (F E) in
/-- The fibres of the bundle `E` with model fibre `F` carry norms that vary continuously: the
fibre norm is a continuous function on the total space. For fibres with inner products over an
`RCLike` field, this is continuity of the fibre metric. -/
class ContinuousFiberNorm : Prop where
  /-- The fibre norm is continuous on the total space. -/
  continuous_norm : Continuous fun z : TotalSpace F E ↦ ‖z.snd‖

end TauCeti

open TauCeti

section Norm

omit [TopologicalSpace B] [NormedAddCommGroup F]

variable [ContinuousFiberNorm F E] {X : Type*} [TopologicalSpace X] {b : X → B}
  {v : ∀ y, E (b y)} {s : Set X} {x : X}

end Norm

section Normalize

variable [NormedSpace ℝ F] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {X : Type*} [TopologicalSpace X] {b : X → B} {v : ∀ y, E (b y)}
  {s : Set X} {x : X}

end Normalize

section Compact

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]

namespace Bundle.Trivialization

end Bundle.Trivialization

end Compact

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [∀ x, InnerProductSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {X : Type*} [TopologicalSpace X] {b : X → B} {v w : ∀ y, E (b y)} {s : Set X} {x : X}

/-! ### The fibrewise Riesz isomorphism -/

namespace TauCeti

variable [CompleteSpace F]

variable [FiniteDimensional 𝕜 F]

end TauCeti
