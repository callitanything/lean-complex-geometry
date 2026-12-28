/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Complex/Finrank.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Exact

/-!
# Real finrank of a compatible complex module

This file records the tower-law dimension formula for a complex module whose real scalar
structure is the ambient one. It is the linear-algebra input for almost-complex even-dimensionality
results, but has no symplectic hypotheses. Consequently a real-linear isomorphism between two such
modules preserves the complex dimension (`LinearEquiv.finrank_complex_eq`) and finite
dimensionality (`LinearEquiv.finiteDimensional_complex`), and one anticommuting with `I`, that is,
a conjugate-linear isomorphism, maps complex bases to complex bases
(`LinearEquiv.exists_basis_coe_eq_comp_of_map_I_smul`). A real space isomorphic to a complex
space with a complex basis of size `k` has real dimension `2 * k`
(`LinearEquiv.finrank_eq_two_mul_of_basis`). Likewise the range of a complex-linear
map has real dimension twice its complex dimension
(`LinearMap.finrank_range_restrictScalars_eq_two_mul`), also when transported to a real-linear
map along real isomorphisms (`LinearMap.finrank_range_eq_two_mul_of_comp_eq`), and its cokernel
has even real dimension (`LinearMap.even_finrank_quotient_range_restrictScalars`). It also records
`Complex.one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ`.
-/

public section

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A compatible complex module structure forces the real dimension to be twice the complex
dimension. This is the ambient-real-structure form of Mathlib's `finrank_real_of_complex`: that
lemma fixes the real structure to be the one induced by restricting scalars
(`Module.complexToReal`), whereas here `V` already carries an ambient `Module ℝ V` made compatible
via `IsScalarTower ℝ ℂ V` (the situation produced by an almost complex structure). -/
theorem finrank_real_eq_two_mul_finrank_complex [Module ℂ V] [IsScalarTower ℝ ℂ V] :
    Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
  rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]

end TauCeti

namespace LinearMap

variable {V W V' W' : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]

end LinearMap
