/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/LinearPMap/Resolvent/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Resolvent
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Continuous inverses of shifts of partial linear maps

For a partial linear map `A` on a module over a ring, `LinearPMap.IsResolventAt`
says that a continuous linear map inverts `lambda • I - A` on the domain of `A`. The inverse
is unique, and its existence defines `LinearPMap.continuousResolventSet` and the chosen map
`LinearPMap.resolvent`. Its complement is `LinearPMap.spectrum`. These notions require only a
topology on the module, with no norm or continuity assumptions on addition or scalar multiplication.

Mathlib's `LinearPMap.resolventSet` asks only that `lambda • I - A` be bijective, and its
`LinearPMap.resolventLM` is the algebraic inverse. Without further structure on `X`, such an
inverse need not be continuous, so the continuous resolvent set can be strictly smaller. Over
commutative rings it is contained in Mathlib's set
(`LinearPMap.continuousResolventSet_subset_resolventSet`), and on it the continuous resolvent is
`LinearPMap.resolventLM` (`LinearPMap.toLinearMap_resolvent`).

Over a noncommutative ring, the scalar expression `x ↦ lambda • x - A x` need not be linear.
The predicate still requires its inverse to be linear over the full scalar ring; a parameter
whose shift is not linear therefore does not belong to the resolvent set.

This file gives the graph characterization, the two inverse identities, the fact that a point of the
resolvent set is not an eigenvalue, and the fact that an operator has no proper extension sharing a
resolvent point. An approximate solution of `(lambda • I - A) x = y` determines the resolvent up to
the resolvent of its error (`LinearPMap.resolvent_apply_eq_sub_of_smul_sub_apply_eq`). The pointwise
resolvent identity holds over rings, as do the commutation of resolvents
(`LinearPMap.resolvent_comm`) and the second resolvent
identity `R_{A+V}(z) - R_A(z) = R_{A+V}(z) V R_A(z)` for a perturbation `V` defined on `dom A`
(`LinearPMap.resolvent_add_sub_apply`). Over commutative rings the first resolvent identity for
continuous linear maps follows from Mathlib's `LinearPMap.resolventLM_sub_resolventLM`. Over
division rings the resolvent at
`lambda` acts on an eigenvector for the eigenvalue `c` as multiplication by `(lambda - c)⁻¹`. For
topological additive groups, an invertible continuous linear perturbation gives another resolvent.
Over commutative rings with continuous scalar multiplication by constants, the resolvent of an
everywhere defined continuous linear operator agrees with Mathlib's algebraic resolvent, and their
spectra agree.

On normed spaces over nontrivially normed fields the continuous linear inverse is bounded;
Neumann perturbations and openness of the resolvent set are developed in
`TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded`.

## References

Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section IV.1;
Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
Chapter 1.
-/

public section

noncomputable section

namespace LinearPMap

section Basic

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜} {R : X →L[𝕜] X}

/-! ## Inverting `lambda • I - A` -/

/-- `IsResolventAt A lambda R` says that the **continuous** operator `R : X →L[𝕜] X` inverts
`lambda • I - A : D(A) → X`: it takes its values in `D(A)`, is a right inverse of
`lambda • I - A` on all of `X`, and is a left inverse of it on `D(A)`.

For an unbounded `A` this replaces the algebraic condition
`IsUnit (algebraMap 𝕜 (X →L[𝕜] X) lambda - A)` behind Mathlib's `resolventSet`, which cannot be
formed because `A` is not an element of `X →L[𝕜] X`. The two conditions agree when `A` is a
continuous linear operator read as an everywhere defined `LinearPMap`; see
`ContinuousLinearMap.mem_continuousResolventSet_toPMap_top_iff`. -/
structure IsResolventAt (A : X →ₗ.[𝕜] X) (lambda : 𝕜) (R : X →L[𝕜] X) : Prop where
  /-- The inverse takes its values in the domain of `A`. -/
  mem_domain (y : X) : R y ∈ A.domain
  /-- `R` is a right inverse: `(lambda • I - A) (R y) = y` for every `y : X`. -/
  smul_sub_apply (y : X) : lambda • R y - A ⟨R y, mem_domain y⟩ = y
  /-- `R` is a left inverse: `R ((lambda • I - A) x) = x` for every `x ∈ D(A)`. -/
  apply_smul_sub (x : A.domain) : R (lambda • (x : X) - A x) = (x : X)

/-- `lambda • I - A` maps `D(A)` onto `X` whenever it has a right inverse. -/
theorem IsResolventAt.smul_sub_surjective (h : IsResolventAt A lambda R) :
    Function.Surjective fun x : A.domain => lambda • (x : X) - A x :=
  fun y => ⟨⟨R y, h.mem_domain y⟩, h.smul_sub_apply y⟩

/-- The right-inverse identity solved for `A`: `A (R y) = lambda • R y - y`. -/
theorem IsResolventAt.apply_eq_smul_sub (h : IsResolventAt A lambda R) (y : X) :
    A ⟨R y, h.mem_domain y⟩ = lambda • R y - y :=
  eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp (h.smul_sub_apply y)).symm

/-! ## The resolvent set and the resolvent -/

/-- The **resolvent set** of an unbounded operator `A : X →ₗ.[𝕜] X`: those `lambda : 𝕜` for which
`lambda • I - A : D(A) → X` is a bijection with continuous linear inverse.

Mathlib's `LinearPMap.resolventSet` drops the continuity requirement on the inverse. -/
def continuousResolventSet (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {lambda | ∃ R : X →L[𝕜] X, IsResolventAt A lambda R}

/-- Exhibiting an inverse puts `lambda` in the resolvent set. -/
theorem IsResolventAt.mem_continuousResolventSet (h : IsResolventAt A lambda R) :
    lambda ∈ continuousResolventSet A :=
  ⟨R, h⟩

/-- An inverse of `lambda • I - A` exists conditionally on `lambda` lying in the resolvent set;
this is what lets `LinearPMap.resolvent` be defined by `Classical.choose`
without a decidability side-condition. -/
private theorem exists_isResolventAt_of_mem (A : X →ₗ.[𝕜] X) (lambda : 𝕜) :
    ∃ R : X →L[𝕜] X, lambda ∈ continuousResolventSet A → IsResolventAt A lambda R := by
  by_cases h : lambda ∈ continuousResolventSet A
  · exact ⟨h.choose, fun _ => h.choose_spec⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- The **resolvent** `R(lambda, A) = (lambda • I - A)⁻¹` of an unbounded operator, as a
continuous linear operator on `X`.

Off the resolvent set the value is an unspecified junk value; every lemma below carries the
hypothesis `lambda ∈ continuousResolventSet A`. Uniqueness of the inverse
(`LinearPMap.IsResolventAt.unique`) makes the choice immaterial on the
resolvent set: `LinearPMap.resolvent_eq_of_isResolventAt` identifies it with
any inverse one can exhibit. -/
noncomputable def resolvent (A : X →ₗ.[𝕜] X) (lambda : 𝕜) : X →L[𝕜] X :=
  (exists_isResolventAt_of_mem A lambda).choose

/-- On the resolvent set, `resolvent A lambda` really does invert `lambda • I - A`. -/
theorem isResolventAt_resolvent (h : lambda ∈ continuousResolventSet A) :
    IsResolventAt A lambda (resolvent A lambda) :=
  (exists_isResolventAt_of_mem A lambda).choose_spec h

/-- The resolvent takes its values in `D(A)`. -/
theorem resolvent_mem_domain (h : lambda ∈ continuousResolventSet A) (y : X) :
    resolvent A lambda y ∈ A.domain :=
  (isResolventAt_resolvent h).mem_domain y

/-- The left-inverse identity `R(lambda) (lambda • x - A x) = x` on `D(A)`. -/
@[simp] theorem resolvent_smul_sub_apply (h : lambda ∈ continuousResolventSet A) (x : A.domain) :
    resolvent A lambda (lambda • (x : X) - A x) = (x : X) :=
  (isResolventAt_resolvent h).apply_smul_sub x

/-- The right-inverse identity solved for `A`: `A R(lambda) y = lambda • R(lambda) y - y`. -/
@[simp] theorem apply_resolvent (h : lambda ∈ continuousResolventSet A) (y : X) :
    A ⟨resolvent A lambda y, resolvent_mem_domain h y⟩ = lambda • resolvent A lambda y - y :=
  (isResolventAt_resolvent h).apply_eq_smul_sub y

/-- A point of the resolvent set is not an eigenvalue: `A x = lambda • x` forces `x = 0`. -/
theorem eq_zero_of_apply_eq_smul (h : lambda ∈ continuousResolventSet A) (x : A.domain)
    (hx : A x = lambda • (x : X)) : x = 0 :=
  Subtype.ext <| by rw [ZeroMemClass.coe_zero, ← resolvent_smul_sub_apply h x, hx, sub_self,
    ContinuousLinearMap.map_zero]

end Basic

/-! ## The resolvent identity -/

section SecondResolvent

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {z : 𝕜}

end SecondResolvent

section Ring

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda mu : 𝕜}

end Ring

/-! ## Mathlib's algebraic resolvent -/

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda mu : 𝕜}

end CommRing

section DivisionRing

variable {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda mu : 𝕜}

/-- The resolvent acts on an eigenvector of `A` for the eigenvalue `c` as multiplication by
`(lambda - c)⁻¹`. For `c = lambda` both sides vanish: a point of the resolvent set is not an
eigenvalue, so the eigenvector is zero. -/
theorem resolvent_apply_of_apply_eq_smul (h : lambda ∈ A.continuousResolventSet) {c : 𝕜}
    (x : A.domain) (hx : A x = c • (x : X)) : A.resolvent lambda x = (lambda - c)⁻¹ • (x : X) := by
  rcases eq_or_ne (lambda - c) 0 with hc | hc
  · rw [← sub_eq_zero.1 hc] at hx
    rw [eq_zero_of_apply_eq_smul h x hx, ZeroMemClass.coe_zero, ContinuousLinearMap.map_zero,
      smul_zero]
  · have hx' : (lambda - c) • A.resolvent lambda x = x := by
      rw [← ContinuousLinearMap.map_smul, sub_smul, ← hx, resolvent_smul_sub_apply h]
    calc A.resolvent lambda x = (lambda - c)⁻¹ • ((lambda - c) • A.resolvent lambda x) :=
          (inv_smul_smul₀ hc _).symm
      _ = (lambda - c)⁻¹ • (x : X) := by rw [hx']

end DivisionRing

/-! ## Invertible perturbations -/

section Perturbation

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜}

end Perturbation

/-! ## The bridge to Mathlib's algebraic resolvent

A continuous linear operator `T : X →L[𝕜] X` becomes an everywhere defined partial linear map
`(T : X →ₗ[𝕜] X).toPMap ⊤`. Its resolvent set and resolvent agree with Mathlib's
`resolventSet 𝕜 T` and `resolvent T`, computed in the algebra `X →L[𝕜] X`. -/

section ContinuousOperator

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
variable {T R : X →L[𝕜] X} {lambda : 𝕜}

end ContinuousOperator

end LinearPMap

end
