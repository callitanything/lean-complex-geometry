/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Topology.Perfect
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Covariant derivatives of sections and evaluation of connection operations

Mathlib's `IsCovariantDerivativeOn` is additive on pairs of sections differentiable at a point of
the set it is a covariant derivative on. This file derives the corresponding statements for
negatives and differences, and iterates additivity to finite sums of sections and to finite linear
combinations with constant coefficients. It also evaluates Mathlib's
`CovariantDerivative.addOneForm` on sections and `CovariantDerivative.difference` on section values
and fibre vectors.

## Main results

* `IsCovariantDerivativeOn.neg` and `IsCovariantDerivativeOn.sub`: a covariant derivative over
  `u` commutes with negation and subtraction of sections differentiable at a point of `u`.
* `IsCovariantDerivativeOn.sum`: a covariant derivative over `u` commutes with finite sums of
  sections differentiable at a point of `u`.
* `IsCovariantDerivativeOn.sum_smul_const`: the same for finite linear combinations with constant
  coefficients.
* `IsCovariantDerivativeOn.leibniz_apply` and
  `CovariantDerivative.covariantDerivative_smul_section_vectorField`: the Leibniz rule for the
  covariant derivative of a function multiple of a section at a tangent vector and along a
  vector field.
* `IsCovariantDerivativeOn.congr_of_eventuallyEq_of_mem`: a covariant derivative over `u` takes
  the same value at a point of `u` on two sections that agree near that point, one of them
  differentiable there, even when `u` is not a neighbourhood of it.
* `IsCovariantDerivativeOn.apply_eq_zero_of_notMem_closure` and
  `CovariantDerivative.apply_eq_zero_of_notMem_closure`: a covariant derivative over `u` of a
  section vanishes at the points of `u` off the closure of the nonzero locus of the section
  (at every such point, for a connection, where `u = Set.univ`).
* `CovariantDerivative.addOneForm_apply`: evaluate a connection perturbed by an
  endomorphism-valued one-form on a section.
* `CovariantDerivative.difference_apply`: evaluate the difference of two connections on the value
  of a section differentiable at the base point.
* `CovariantDerivative.difference_apply_eq_extend`: evaluate the difference of two connections on
  a fibre vector using a local extension.
* `CovariantDerivative.difference_self`: the difference of a connection with itself vanishes.
-/

public section

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace IsCovariantDerivativeOn

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {u : Set M}
  {σ σ' : Π x : M, V x} {x : M}

/-- A covariant derivative over `u` commutes with finite sums of sections differentiable at a
point of `u`. -/
theorem sum (hcov : IsCovariantDerivativeOn F cov u) {κ : Type*} {s : Finset κ}
    {τ : κ → Π x : M, V x} (hτ : ∀ i ∈ s, MDiffAt (T% (τ i)) x) (hx : x ∈ u := by trivial) :
    cov (∑ i ∈ s, τ i) x = ∑ i ∈ s, cov (τ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hcov.zero hx
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hτ
    have hsum : MDiffAt (T% (∑ j ∈ s, τ j)) x := by
      simpa [Finset.sum_apply] using
        MDifferentiableAt.sum_section (t := fun j (y : M) ↦ τ j y) (s := s) hτ.2
    rw [Finset.sum_insert hi, hcov.add hτ.1 hsum hx, ih hτ.2, Finset.sum_insert hi]

end IsCovariantDerivativeOn

namespace CovariantDerivative

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]

end CovariantDerivative
