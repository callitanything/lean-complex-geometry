/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Module/LinearMap/UnitSMul.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Rescaling linear maps by a unit

Scaling a semilinear map by a unit acting through the target semiring preserves its range
(`LinearMap.range_smul_of_isUnit`).

Multiplying a linear map over a commutative semiring by a unit `c` changes neither its kernel nor
its range. Hence it preserves bijectivity (`LinearMap.bijective_smul_iff`) and exactness in either
position (`LinearMap.exact_smul_left_iff`, `LinearMap.exact_smul_right_iff`). Over a field, every
nonzero scalar is a unit, for instance the signs `(-1) ^ m` relating the principal symbol of a
formal adjoint to the adjoint of a principal symbol.
-/

public section

open Function
open scoped Pointwise

namespace LinearMap

section Semilinear

variable {C R S M N : Type*} [Monoid C] [Semiring R] [Semiring S]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
  [DistribMulAction C N] [SMulCommClass S C N] [SMul C S] [IsScalarTower C S N]
  {σ : R →+* S} {c : C}

end Semilinear

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P] {c : R}

/-- Multiplying a linear map by a unit does not change its bijectivity. -/
theorem bijective_smul_iff (hc : IsUnit c) (f : M →ₗ[R] N) : Bijective (c • f) ↔ Bijective f := by
  rw [coe_smul]
  exact Bijective.of_comp_iff' hc.smul_bijective f

end LinearMap
