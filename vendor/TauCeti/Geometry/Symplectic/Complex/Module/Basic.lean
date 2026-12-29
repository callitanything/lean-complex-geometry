/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Symplectic/Complex/Module/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Complex.Realification
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.ConstMulAction

import TauCeti.LinearAlgebra.Complex.Orientation

/-!
# Almost complex structures as complex module structures

A pointwise almost complex structure `J` on a real module `V` (a real-linear endomorphism with
`J ∘ J = -1`, from `TauCeti.AlmostComplexStructure`) is the same data as a complex vector space
structure on `V` extending the real one: scalar multiplication by `a + b·i` is `a • v + b • J v`,
and conversely multiplication by `i` recovers `J`. This file makes that classical correspondence
(McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, Section 2.1) precise.

The forward direction `AlmostComplexStructure.complexModule` turns `J` into a `Module ℂ V`; it is
deliberately a `def`, not an instance, because the complex structure depends on the chosen `J` and
is not canonical. The backward direction `AlmostComplexStructure.ofComplexModule` reads an almost
complex structure off any complex module structure compatible with the real scalars. The round-trip
lemmas say that `ofComplexModule` applied to `complexModule J` returns `J`, and that the module
structure induced from `ofComplexModule` recovers the original complex module structure.

## Main declarations

* `TauCeti.AlmostComplexStructure.complexModule`: the `Module ℂ V` with
  `(a + b·i) • v = a • v + b • J v`.
* `TauCeti.AlmostComplexStructure.complexModule_smul_def`: the defining scalar action.
* `TauCeti.AlmostComplexStructure.complexModule_I_smul`: `i • v = J v` in the induced module.
* `TauCeti.AlmostComplexStructure.complexModule_ofReal_smul`: the induced action restricts to the
  original real action.
* `TauCeti.AlmostComplexStructure.complexModule_isScalarTower`: `ℝ`, `ℂ`, `V` form a scalar tower.
* `TauCeti.AlmostComplexStructure.complexModule_continuousConstSMul`: for a continuous `J` on a
  topological module, multiplication by each complex scalar is continuous.
* `TauCeti.AlmostComplexStructure.ofRestrictScalars`: the canonical almost complex structure
  on a complex module with scalars restricted to the reals, using `RestrictScalars.realModule`.
* `TauCeti.AlmostComplexStructure.ofComplexModule`: the almost complex structure `v ↦ i • v` on a
  complex module.
* `TauCeti.AlmostComplexStructure.ofComplexModule_complexModule`: the round trip recovers `J`.
* `TauCeti.AlmostComplexStructure.complexModule_ofComplexModule`: the opposite round trip
  recovers the original complex module structure.
* `TauCeti.AlmostComplexStructure.exists_basis_apply_one_eq`: in finite dimension, `J` has an
  adapted real basis `(v₁, J v₁, …, vₙ, J vₙ)`, the real basis underlying a basis of the induced
  complex vector space.
* `TauCeti.AlmostComplexStructure.span_image_fst_lt_mem_invtSubmodule`: for an adapted basis, the
  span of the first `i` adapted pairs is `J`-invariant.
* `TauCeti.AlmostComplexStructure.complexRealFrame`: the real frame `(u₀, J u₀, u₁, J u₁, …)` of a
  family `u`, the real family underlying `u` in the induced complex vector space.
-/

public section

namespace TauCeti

namespace AlmostComplexStructure

variable {V : Type*}

section ToComplex

variable [AddCommGroup V] [Module ℝ V]

/-- The complex vector space structure on a real module `V` induced by an almost complex
structure `J`: the scalar `a + b·i` acts as `a • v + b • J v`.

This is a `def` rather than an instance because the complex structure is not canonical: it depends
on the chosen `J`. It uses `Complex.liftAux` to extend the real scalars through the endomorphism
algebra. Restricted to the real scalars it is the original `Module ℝ V`
(`complexModule_isScalarTower`, `complexModule_ofReal_smul`). -/
@[implicit_reducible]
def complexModule (J : AlmostComplexStructure V) : Module ℂ V :=
  Module.compHom V (Complex.liftAux J.toLinearMap (by
    simpa only [Module.End.mul_eq_comp, Module.End.one_eq_id] using J.square_neg)).toRingHom

/-- The defining formula for the complex action induced by an almost complex structure. -/
@[simp]
lemma complexModule_smul_def (J : AlmostComplexStructure V) (z : ℂ) (v : V) :
    letI := J.complexModule
    z • v = z.re • v + z.im • J v := by
  let := J.complexModule
  rw [MulAction.compHom_smul_def, Module.End.smul_def]
  exact congrArg (fun f : Module.End ℝ V => f v) (Complex.liftAux_apply J.toLinearMap _ z)

/-- The induced complex action restricts along `ℝ → ℂ` to the original real action. -/
lemma complexModule_ofReal_smul (J : AlmostComplexStructure V) (r : ℝ) (v : V) :
    letI := J.complexModule
    (r : ℂ) • v = r • v := by
  let := J.complexModule
  simp

/-- `ℝ`, `ℂ`, and `V` form a scalar tower for the induced complex structure: the real scalars act
the same whether through `ℝ` or through `ℂ`. -/
lemma complexModule_isScalarTower (J : AlmostComplexStructure V) :
    letI := J.complexModule
    IsScalarTower ℝ ℂ V := by
  let := J.complexModule
  exact IsScalarTower.of_algebraMap_smul fun r v => by
    simpa only [Complex.coe_algebraMap] using J.complexModule_ofReal_smul r v

end ToComplex

section OfComplex

variable [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

end OfComplex

section Basis

variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

end Basis

/-! ### Complex frames -/

section Frame

variable [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V) {r : ℕ}

end Frame

end AlmostComplexStructure

end TauCeti


namespace TauCeti.AlmostComplexStructure

end TauCeti.AlmostComplexStructure
