/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Eigenspace/Involution.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RingTheory.Idempotents.SquareRootOne

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.End.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Trace

/-!
# The eigenspace projections of an involution

Let `g` be an involution of a module `Y` over a commutative ring `k` in which `2` is invertible,
and let `μ : k` with `μ * μ = 1`. Then `μ • g` squares to `1`, so `½ (1 + μ g)`
(`TauCeti.halfOneAdd k (μ • g)`) projects `Y` onto the `μ`-eigenspace of `g`. It fixes that
eigenspace and kills the `-μ`-eigenspace, and the projections for `μ` and `-μ` add up to the
identity.

## Main definitions

* `Module.End.eigenProjOfInvolutive`: the projection `½ (1 + μ g) : Y → Eig(g, μ)`.

## Main results

* `Module.End.coe_eigenProjOfInvolutive_apply`: the projection is `y ↦ ½ (y + μ g y)`.
* `Module.End.apply_eigenProjOfInvolutive`: `g` acts by `μ` on its image.
* `Module.End.eigenProjOfInvolutive_apply_of_mem`: it fixes the `μ`-eigenspace.
* `Module.End.eigenProjOfInvolutive_apply_of_mem_neg`: it kills the `ν`-eigenspace for `μ ν = -1`.
* `Module.End.eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg`: the projections for `μ` and
  `-μ` add up to the identity.
* `Module.End.eq_neg_smul_one_of_eigenspace_eq_bot`,
  `Module.End.eigenspace_eq_bot_iff_eq_neg_smul_one`: the `μ`-eigenspace of `g` is trivial only if
  `g = -μ • 1`, and, if `2` is a non-zero-divisor on `Y`, exactly then; for `μ = 1`, an involution
  has no nonzero fixed vector exactly when it is `-1`.
* `Module.End.hasEigenvalue_or_neg_of_involutive`: hence one of these eigenspaces is nonzero if
  `Y` is nontrivial, with no hypothesis on `2`.
* `Module.End.finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two`: on a plane over a
  field, every `μ`-eigenspace of an involution that is not a scalar is a line, in every
  characteristic.
* `Module.End.exists_apply_eq_one_and_apply_eq_neg_of_involutive`: over a field in which `2` is
  invertible, a nonzero functional `φ` with `φ ∘ g = -φ` takes the value `1` on the
  `-1`-eigenspace of `g`.
* `Module.End.isIdempotentElem_halfOneAdd_of_involutive`: `½ (1 + g)` is idempotent for an
  involution `g`.
* `Module.End.range_halfOneAdd_of_involutive`, `Module.End.ker_halfOneAdd`: `½ (1 + g)` has range
  the `1`-eigenspace and kernel the `-1`-eigenspace of `g`.
* `Module.End.finrank_centralizer_of_involutive`,
  `Module.End.finrank_centralizer_inf_ker_trace_of_involutive`: **the centralizer of an
  involution.** If the `±1`-eigenspaces of an involution `g` of a finite-dimensional vector space
  have dimensions `a` and `b`, the endomorphisms commuting with `g` form a space of dimension
  `a ^ 2 + b ^ 2`, and those of trace zero a space of dimension `a ^ 2 + b ^ 2 - 1`.

The last two are the archimedean local counts of Galois deformation theory: for a Galois
representation `V` of a number field and a real place with complex conjugation `c`, they compute
`h⁰(⟨c⟩, ad V)` and `h⁰(⟨c⟩, ad⁰ V)`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §8.4.
-/

public section

noncomputable section

namespace Module.End

open TauCeti

variable {k Y : Type*} [CommRing k] [Invertible (2 : k)] [AddCommGroup Y] [Module k Y]
  {g : Module.End k Y}

/-- The projection `½ (1 + μ g)` of `Y` onto the `μ`-eigenspace of an involution `g`, for
`μ * μ = 1`. -/
def eigenProjOfInvolutive (hg : Function.Involutive g) {μ : k} (hμ : μ * μ = 1) :
    Y →ₗ[k] g.eigenspace μ :=
  LinearMap.codRestrict _ (halfOneAdd k (μ • g)) fun y ↦ by
    have h : g * halfOneAdd k (μ • g) = μ • halfOneAdd k (μ • g) := by
      conv_rhs => rw [← mul_halfOneAdd k (smul_mul_smul_self_eq_one hg hμ)]
      rw [smul_mul_assoc, smul_smul, hμ, one_smul]
    exact mem_eigenspace_iff.2 (LinearMap.congr_fun h y)

/-- The projection onto the `μ`-eigenspace of an involution is `y ↦ ½ (y + μ g y)`. -/
@[simp]
theorem coe_eigenProjOfInvolutive_apply (hg : Function.Involutive g) {μ : k} (hμ : μ * μ = 1)
    (y : Y) : (eigenProjOfInvolutive hg hμ y : Y) = (⅟2 : k) • (y + μ • g y) := by
  simp [eigenProjOfInvolutive, halfOneAdd_def]

section Centralizer

variable {k Y : Type*} [CommRing k] [Invertible (2 : k)] [AddCommGroup Y] [Module k Y]
  {g : Module.End k Y}

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {g : Module.End K V}

end Centralizer

end Module.End
