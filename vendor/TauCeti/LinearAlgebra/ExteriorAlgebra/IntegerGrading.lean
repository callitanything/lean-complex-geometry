/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/ExteriorAlgebra/IntegerGrading.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The integer grading of an exterior algebra

The exterior algebra `Λ_R M` is graded by exterior degree, with pieces the exterior powers
`⋀[R]^n M`; Mathlib records this as an `ℕ`-graded algebra.  Extending by zero in negative degrees
gives the cohomological `ℤ`-grading (`TauCeti.ExteriorAlgebra.integerGrading`), in which the
generators `ι R m` have degree one.

For this grading the grade involution is the sign `(-1) ^ p` on the piece of degree `p`, a
contraction lowers the degree by one, and left multiplication by a generator raises it by one.

## Main definitions

* `TauCeti.ExteriorAlgebra.integerGrading`: the `ℤ`-grading of `Λ_R M` by exterior degree.
* `TauCeti.ExteriorAlgebra.integerGradedAlgebra`: `Λ_R M` as a `ℤ`-graded algebra.
* `TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading`: for an `S`-algebra `R`, the same
  grading by `S`-submodules, making `Λ_R M` a `ℤ`-graded `S`-algebra.

## Main results

* `TauCeti.ExteriorAlgebra.involute_of_mem_integerGrading`: the grade involution is `p.negOnePow`
  on the piece of degree `p`.
* `ExteriorAlgebra.map_involute_of_map_mem_integerGrading`: any additive map shifting the
  integer grading by `r` intertwines the grade involution by `r.negOnePow`.
* `TauCeti.ExteriorAlgebra.contractLeft_mem_integerGrading`: contraction has degree `-1`.
* `TauCeti.ExteriorAlgebra.ι_mul_mem_integerGrading`: left multiplication by a generator has
  degree one.
* `TauCeti.ExteriorAlgebra.mul_self_eq_zero_of_mem_integerGrading_one`: degree-one elements square
  to zero.
* `TauCeti.ExteriorAlgebra.map_mem_integerGrading_of_map_mem_exteriorPower`: a map raising the
  exterior degree by `r` raises the integer degree by `r`.
* `TauCeti.ExteriorAlgebra.map_mem_integerGrading`: the map of exterior algebras induced by a
  linear map has degree zero.
* `TauCeti.ExteriorAlgebra.involute_of_mem_restrictScalarsIntegerGrading`,
  `TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading_natCast`: the restricted grading has the
  same pieces and the same signs.
-/

public section

open CliffordAlgebra

namespace TauCeti.ExteriorAlgebra

variable (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The cohomological `ℤ`-grading of the exterior algebra by exterior degree: the `n`-th exterior
power in degree `n ≥ 0`, and zero in negative degrees. -/
def integerGrading : ℤ → Submodule R (ExteriorAlgebra R M) :=
  Graded.extendByZero fun n : ℕ ↦ ⋀[R]^n M

/-- The exterior algebra is a `ℤ`-graded algebra for `integerGrading`, as the extension by zero of
the exterior powers. -/
@[instance_reducible]
noncomputable def integerGradedAlgebra : GradedAlgebra (integerGrading R M) :=
  Graded.gradedAlgebraExtendByZero _

attribute [instance] integerGradedAlgebra

variable {R M}

/-- In a nonnegative degree the integer grading is the exterior power. -/
@[simp]
theorem integerGrading_natCast (n : ℕ) : integerGrading R M n = ⋀[R]^n M :=
  Graded.extendByZero_natCast _ n

/-- The integer grading vanishes in negative degrees. -/
theorem integerGrading_of_neg {p : ℤ} (hp : p < 0) : integerGrading R M p = ⊥ :=
  Graded.extendByZero_of_neg _ hp

end TauCeti.ExteriorAlgebra

namespace TauCeti.ExteriorAlgebra

section RestrictScalars

variable (S R M : Type*) [CommRing S] [CommRing R] [Algebra S R] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower S R M]

variable {S R M}

end RestrictScalars

end TauCeti.ExteriorAlgebra

namespace ExteriorAlgebra

open TauCeti.ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

end ExteriorAlgebra
