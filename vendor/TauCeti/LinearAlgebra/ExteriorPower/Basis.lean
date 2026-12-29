/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/ExteriorPower/Basis.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Order.Hom.PowersetCard

/-!
# Action and trace formulas in exterior-power bases

A basis of a module induces a basis of each exterior power, indexed by subsets of the basis
indices. An endomorphism diagonal in the original basis acts diagonally in this exterior-power
basis, with eigenvalues given by products over the indexing subsets. Their sum is the trace.

A basis indexed by `Fin n` identifies the degree-`n` exterior power with the scalars by sending an
exterior product to its determinant against that basis. More generally, any finite linearly ordered
basis induces a trivialisation `Module.Basis.exteriorPowerFinrankEquiv` of the degree-`finrank`
exterior power sending its exterior-power basis vector to `1`. The induced endomorphism acts by its
determinant in this degree, and a change of `n` vectors by a square matrix multiplies their
exterior product by its determinant. These formulas hold over every commutative ring, including
the zero ring. When the ring is nontrivial, `n` is the module's rank and this is its top exterior
power.

## Main definitions

* `Module.Basis.exteriorPowerTopEquiv` identifies the degree-`n` exterior power with the scalars
  for a basis indexed by `Fin n`.
* `Module.Basis.exteriorPowerFinrankEquiv` identifies the degree-`Module.finrank R M` exterior
  power with the scalars for any finite linearly ordered basis.

## Main results

* `Module.Basis.toMatrix_exteriorPower_map` expresses the induced matrix in terms of minors.
* `RingHom.map_toMatrix_exteriorPower` changes the coefficient ring of the induced matrix.
* `Module.Basis.map_exteriorPower_of_apply` gives the eigenvalues in the exterior-power basis.
* `Module.Basis.trace_map_exteriorPower_of_apply` sums those eigenvalues to compute the trace.
* `Module.Basis.exteriorPower_ιMulti_eq_det_smul` expands a degree-`n` exterior product in terms
  of the wedge of a basis indexed by `Fin n`.
* `Module.Basis.map_exteriorPower_top_eq_det_smul` gives the degree-`n` action as its determinant
  for a basis indexed by `Fin n`.
* `Module.Basis.exteriorPowerTopEquiv_map` gives the scalar coordinate formula for every
  endomorphism in this identification.
* `Module.Basis.isUnit_apply_ιMulti`: every trivialisation of the degree-`n` exterior power
  sends the exterior product of a basis indexed by `Fin n` to a unit.
* `LinearMap.map_exteriorPower_finrank_eq_det_smul` gives the action in degree `Module.finrank`
  as its determinant, and `LinearMap.ιMulti_comp_eq_det_smul` the same on exterior products in the
  exterior algebra.
* `Module.Basis.trace_map_exteriorPower_top` gives the degree-`n` trace as the determinant
  for a basis indexed by `Fin n`.
* `exteriorPower.ιMulti_sum_smul` and `AlternatingMap.map_sum_smul`: replacing a family of `n`
  vectors by its combinations with the rows of a square matrix `A` multiplies its exterior
  product, and the value of every alternating map on it, by `det A`.
* `AlternatingMap.map_col_eq_sum_det_submatrix`: expansion of an alternating `k`-form on the
  columns of a matrix in terms of `k × k` minors, via the standard exterior-power basis.

## References

The results use Mathlib's exterior-power basis from `Mathlib.LinearAlgebra.ExteriorPower.Basis`,
by Sophie Morel and Daniel Morrison, and the determinant of a family against a basis from
`Mathlib.LinearAlgebra.Determinant`.

`AlternatingMap.map_col_eq_sum_det_submatrix` ports and generalizes
`New.alternatingMap_eq_sum_minors` from `src/Lib/General/LinearAlgebra/MinorProducts.lean` of the
shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
<https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
(Apache 2.0), to arbitrary `R`-module codomains.
-/

public section

universe u w

variable {R : Type u} {M : Type w}

namespace exteriorPower

section Diagonal

variable [CommRing R]
variable {I : Type*} [LinearOrder I]
variable [AddCommGroup M] [Module R M]

end Diagonal

section Trace

variable [CommRing R]
variable {I : Type*} [Fintype I]
variable [AddCommGroup M] [Module R M]

end Trace

section Top

variable [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- Given a basis indexed by `Fin n`, an exterior product of `n` vectors is the determinant of
that family against the basis, times the exterior product of the basis. -/
theorem _root_.Module.Basis.exteriorPower_ιMulti_eq_det_smul (b : Module.Basis (Fin n) R M)
    (v : Fin n → M) :
    ιMulti R n v = b.det v • ιMulti R n ⇑b := by
  -- Compare both sides coordinatewise in the basis of `⋀[R]^n M` induced by `b`: each coordinate
  -- is an `R`-valued alternating form, hence a multiple of `b.det`.
  refine (b.exteriorPower n).ext_elem fun s ↦ ?_
  have := congr($(((ιMultiDual R n b s).compAlternatingMap (ιMulti R n)).eq_smul_basis_det b) v)
  simpa [basis_repr_apply, mul_comm, -ιMultiDual_apply_ιMulti] using this

/-- For a basis indexed by `Fin n`, an endomorphism acts on the degree-`n` exterior power as
multiplication by its determinant. -/
theorem _root_.Module.Basis.map_exteriorPower_top_eq_det_smul (b : Module.Basis (Fin n) R M)
    (f : M →ₗ[R] M) :
    map n f = LinearMap.det f • LinearMap.id := by
  refine LinearMap.ext_on (ιMulti_span R n M) ?_
  rintro _ ⟨v, rfl⟩
  rw [map_apply_ιMulti, b.exteriorPower_ιMulti_eq_det_smul (f ∘ v),
    b.exteriorPower_ιMulti_eq_det_smul v, Module.Basis.det_comp, mul_smul, LinearMap.smul_apply,
    LinearMap.id_apply]

/-- A basis indexed by `Fin n` identifies the degree-`n` exterior power with the scalars by
sending an exterior product of vectors to their determinant against the basis. -/
noncomputable def _root_.Module.Basis.exteriorPowerTopEquiv (b : Module.Basis (Fin n) R M) :
    ⋀[R]^n M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (alternatingMapLinearEquiv b.det)
    (LinearMap.toSpanSingleton R (⋀[R]^n M) (ιMulti R n ⇑b))
    (by
      ext
      simp [Module.Basis.det_self])
    (by
      refine LinearMap.ext_on (ιMulti_span R n M) ?_
      rintro _ ⟨v, rfl⟩
      simp [b.exteriorPower_ιMulti_eq_det_smul v, Module.Basis.det_self])

/-- The identification for a basis indexed by `Fin n` sends an exterior product to its determinant
against the basis. -/
@[simp]
lemma _root_.Module.Basis.exteriorPowerTopEquiv_apply_ιMulti (b : Module.Basis (Fin n) R M)
    (v : Fin n → M) :
    b.exteriorPowerTopEquiv (ιMulti R n v) = b.det v := by
  simp [Module.Basis.exteriorPowerTopEquiv]

/-- In top exterior-power coordinates, every endomorphism acts by its determinant. This includes
singular maps, rank zero and the zero coefficient ring. -/
theorem _root_.Module.Basis.exteriorPowerTopEquiv_map (b : Module.Basis (Fin n) R M)
    (f : M →ₗ[R] M) (x : ⋀[R]^n M) :
    b.exteriorPowerTopEquiv (map n f x) = LinearMap.det f * b.exteriorPowerTopEquiv x := by
  rw [b.map_exteriorPower_top_eq_det_smul, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    smul_eq_mul]

end Top

end exteriorPower

namespace AlternatingMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

end AlternatingMap

namespace AlternatingMap

end AlternatingMap

namespace Module.Basis

variable {R M N I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [LinearOrder I] [Fintype I] [LinearOrder J] [Finite J]

end Module.Basis

namespace RingHom

variable {R S I J : Type*} [CommRing R] [CommRing S] [LinearOrder I] [Fintype I]
  [LinearOrder J] [_root_.Finite J]

end RingHom
