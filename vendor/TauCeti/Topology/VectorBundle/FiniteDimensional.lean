/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/FiniteDimensional.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite-rank vector bundles: products of fibres and maps between fibres

For a vector bundle `E` with finite-dimensional model fibre `F` and finitely many base points
`x : ι → B`, the product `Π i, E (x i)` of the fibres is finite-dimensional
(`VectorBundle.finiteDimensional_pi`), of dimension `Nat.card ι * finrank R F`
(`VectorBundle.finrank_pi`). The fibres are also finite-dimensional over every division ring over
which the scalars are finite-dimensional, such as `ℝ` for a complex vector bundle
(`VectorBundle.finiteDimensional_of_isScalarTower`).

A bijective linear map between the fibres `E x → E' x` of two vector bundles forces their model
fibres to have the same rank (`TauCeti.finrank_eq_of_bijective_fiber`), and if the zero map
`E x → E' x` is bijective, both model fibres are zero
(`TauCeti.subsingleton_of_bijective_zero_fiber`). Complementary subspaces of a fibre have ranks
adding up to that of the model fibre (`TauCeti.finrank_add_finrank_eq_of_isCompl`).
-/

public section

namespace VectorBundle

open Bundle Module

variable (R : Type*) {B : Type*} (F : Type*) (E : B → Type*)
  [NontriviallyNormedField R] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)]
  [NormedAddCommGroup F] [NormedSpace R F]
  [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module R (E x)] [VectorBundle R F E]
  [FiniteDimensional R F]

include F

end VectorBundle

namespace TauCeti

open Bundle Module

variable {R B F F' : Type*} {E E' : B → Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F] [TopologicalSpace (TotalSpace F E)]
  [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module R (E x)] [VectorBundle R F E]
  [NormedAddCommGroup F'] [NormedSpace R F'] [TopologicalSpace (TotalSpace F' E')]
  [(x : B) → TopologicalSpace (E' x)] [FiberBundle F' E']
  [(x : B) → AddCommGroup (E' x)] [(x : B) → Module R (E' x)] [VectorBundle R F' E']

include F F'

/-- A bijective linear map between the fibres `E x → E' x` of two vector bundles forces the model
fibres to have the same rank. -/
theorem finrank_eq_of_bijective_fiber {x : B} {f : E x →ₗ[R] E' x} (hf : Function.Bijective f) :
    finrank R F = finrank R F' := by
  rw [← VectorBundle.finrank_eq R F E x, ← VectorBundle.finrank_eq R F' E' x]
  exact (LinearEquiv.ofBijective f hf).finrank_eq

end TauCeti

namespace TauCeti

open Bundle Module

variable {R B : Type*} (F : Type*) {E : B → Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F] [FiniteDimensional R F]
  [TopologicalSpace (TotalSpace F E)] [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module R (E x)] [VectorBundle R F E]

end TauCeti
