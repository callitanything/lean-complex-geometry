/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Module/ZLattice/Dual.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.Basis.RestrictScalars

/-!
# The dual lattice in a real inner product space

For a `ℤ`-submodule `L` of a real inner product space `E`, the *dual lattice*

`L^∨ = {x ∈ E | ⟪x, y⟫ ∈ ℤ for all y ∈ L}`

is Mathlib's `BilinForm.dualSubmodule` of the inner product `innerₗ E`, with `ℤ` as
the ring of coefficients. This file names that submodule `ZLattice.dual` and develops the part of
its theory that holds in a finite-dimensional space: the dual of a full lattice is again a full
lattice (`ZLattice.dual` carries `DiscreteTopology` and `IsZLattice` instances), and taking the
dual twice gives back every discrete lattice, full or not (`ZLattice.dual_dual`).

Both facts come from the dual-basis description of Mathlib: the dual of the `ℤ`-span of an
`ℝ`-basis `b` is the `ℤ`-span of the basis dual to `b` for the inner product
(`ZLattice.dual_span_basis`), and a full lattice is the `ℤ`-span of an `ℝ`-basis. In particular the
`ℤ`-span of an orthonormal basis is its own dual (`ZLattice.dual_span_orthonormalBasis`), the
self-duality of `ℤⁿ ⊆ ℝⁿ`. A discrete lattice that does not span is full in its real span `K`, and
every vector orthogonal to `K` lies in `L^∨` (`ZLattice.mem_dual_of_mem_orthogonal_span`) together
with all its real multiples, so no vector outside `K` lies in the dual of `L^∨`.

The dual is antitone, and it commutes with pulling a lattice back along a linear isometry
equivalence (`ZLattice.dual_comap`), so every notion defined from it is an isometry invariant.
Along a general continuous linear equivalence `e` of complete spaces the dual is pulled back along
the adjoint of `e⁻¹` instead (`ZLattice.dual_comap_continuousLinearEquiv`): the dual of `A L` is
`(A⁻¹)ᵀ L^∨`, the transport of dual lattices under a linear change of variables.

Duals taken inside a subspace `K` are slices of the ambient dual. The dual of the orthogonal
projection `π(L)` of any lattice to `K`, taken inside `K`, is `L^∨ ∩ K`
(`ZLattice.dual_map_orthogonalProjectionOnto`), and so is the dual of `L` inside `K` when `L ⊆ K`
(`ZLattice.dual_comap_subtype_of_le`). In particular a discrete lattice `L` is full in its real span
`W`, and `L^∨ ∩ W` is its dual there, again a full lattice in `W`, although `L^∨` itself contains
`Wᗮ` and need not be discrete.

This is the dual lattice entering Poisson summation over a lattice, and the integrality,
evenness and unimodularity of a lattice in `TauCeti/Algebra/Module/ZLattice/Integral.lean` are
defined from it.

## Main definitions

* `ZLattice.dual L`: the dual of `L : Submodule ℤ E` with respect to the inner product.
* `OrthonormalBasis.latticeEquiv` converts between integer coordinates and lattice vectors
  using `Module.Basis.restrictScalars`.
* `ZLattice.basisSpanOrthonormalBasis b`: an orthonormal basis `b` as a `ℤ`-basis of its
  `ℤ`-span.
* `ZLattice.dualComapEquiv L e`: the `ℤ`-linear equivalence `(e⁻¹ L)^∨ ≃ₗ[ℤ] L^∨` induced by a
  linear isometry equivalence `e`.

## Notation

* `L^∨`: the dual lattice `ZLattice.dual L`, scoped in `ZLattice`.

## Main statements

* `ZLattice.mem_dual`: `x ∈ dual L` if and only if `⟪x, y⟫` is an integer for every `y ∈ L`.
* `ZLattice.dual_span_basis`: the dual of the `ℤ`-span of an `ℝ`-basis is the `ℤ`-span of its
  dual basis.
* `ZLattice.dual_span_orthonormalBasis`: the `ℤ`-span of an orthonormal basis is self-dual.
* `ZLattice.dual_span_singleton`: the dual of `c ℤ ⊆ ℝ` (`c ≠ 0`) is `c⁻¹ ℤ`.
* `ZLattice.dual_span_one_half`, `ZLattice.span_two_lt_span_one_half`,
  `ZLattice.dual_span_one_half_lt`: the dual of `½ ℤ ⊆ ℝ` is `2 ℤ`, strictly contained in `½ ℤ`.
* `ZLattice.dual_span_singleton_le_self_iff`, `ZLattice.dual_span_singleton_lt_self_iff`:
  criteria on `c : ℝ` for `(c ℤ)^∨ ≤ c ℤ` and `(c ℤ)^∨ < c ℤ`.
* `ZLattice.inf_dual_span_singleton_eq_bot_of_irrational_sq`: when `c²` is irrational, `c ℤ ⊆ ℝ`
  meets its dual `c⁻¹ ℤ` only at `0`.
* `ZLattice.mem_dual_of_mem_orthogonal_span`: a vector orthogonal to `L` lies in `L^∨`.
* `ZLattice.dual_dual`: the dual of the dual of a discrete lattice in a finite-dimensional space is
  the lattice itself.
* `ZLattice.exists_mem_dual_inner_ne_zero`: the dual of a discrete lattice in a finite-dimensional
  space separates points: every nonzero vector pairs nontrivially with some vector of `L^∨`.
* `ZLattice.span_eq_top_of_finite_quotient_smul_submoduleOf_dual`: a lattice in a
  finite-dimensional space with finite quotient `L^∨ ⧸ (cL ∩ L^∨)`, for some real `c`, spans the
  space.
* `ZLattice.dual_comap`: the dual commutes with pulling back along a linear isometry equivalence.
* `ZLattice.dual_comap_continuousLinearEquiv`: the dual of the pullback along a continuous linear
  equivalence `e` is the pullback of the dual along the adjoint of `e⁻¹`.
* `ZLattice.dual_map_orthogonalProjectionOnto`: the dual of the orthogonal projection of `L` to a
  subspace `K`, taken inside `K`, is `L^∨ ∩ K`.
* `ZLattice.dual_comap_subtype_of_le`: for `L ⊆ K`, the dual of `L` taken inside `K` is
  `L^∨ ∩ K`.
* `ZLattice.instDiscreteTopologyComapDualSpanSubtype`,
  `ZLattice.instIsZLatticeComapDualSpanSubtype`: for a discrete lattice `L` in a
  finite-dimensional space, `L^∨ ∩ span ℝ L` is a full lattice in `span ℝ L`.

## References

* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in `ℝⁿ`*, Quart. J. Math. 74
  (2023), 1253–1294, DOI 10.1093/qmath/haad008, Proposition B.5, p.1291, with its pairing proof.
  This is the source of `ZLattice.dual_map_orthogonalProjectionOnto`.
-/

public section

open Module Submodule
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

universe u

namespace ZLattice

variable {E : Type u} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The dual lattice of `L : Submodule ℤ E`: the vectors whose inner product with every vector of
`L` is an integer. It is Mathlib's `BilinForm.dualSubmodule` of the inner product. -/
noncomputable def dual (L : Submodule ℤ E) : Submodule ℤ E :=
  BilinForm.dualSubmodule (innerₗ E) L

theorem dual_def (L : Submodule ℤ E) : dual L = BilinForm.dualSubmodule (innerₗ E) L :=
  (rfl)

/-- A vector lies in the dual lattice exactly when its inner product with every vector of `L` is
an integer. -/
@[simp]
theorem mem_dual {L : Submodule ℤ E} {x : E} : x ∈ dual L ↔ ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := by
  simp only [dual_def, BilinForm.mem_dualSubmodule, Submodule.mem_one, innerₗ_apply_apply,
    algebraMap_int_eq, eq_intCast, eq_comm]

/-- The dual of the `ℤ`-span of an `ℝ`-basis is the `ℤ`-span of the dual basis for the inner
product. -/
theorem dual_span_basis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    dual (span ℤ (Set.range b)) =
      span ℤ (Set.range (BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b)) :=
  BilinForm.dualSubmodule_span_of_basis (innerₗ E) TauCeti.nondegenerate_inner b

section

variable {ι : Type*} [Fintype ι]

/-- The linear equivalence from integer coordinates to the lattice spanned by `o`. -/
noncomputable def _root_.OrthonormalBasis.latticeEquiv (o : OrthonormalBasis ι ℝ E) :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o.toBasis) :=
  (o.toBasis.restrictScalars ℤ).equivFun.symm

/-- The lattice equivalence is the inverse coordinate map of the restricted basis. -/
theorem _root_.OrthonormalBasis.latticeEquiv_def (o : OrthonormalBasis ι ℝ E) :
    o.latticeEquiv = (o.toBasis.restrictScalars ℤ).equivFun.symm := (rfl)

/-- The real coordinates of an integer lattice vector are its integer coordinates cast to `ℝ`. -/
@[simp↓]
theorem _root_.OrthonormalBasis.repr_latticeEquiv (o : OrthonormalBasis ι ℝ E)
    (n : ι → ℤ) (i : ι) : o.repr (o.latticeEquiv n : E) i = (n i : ℝ) := by
  rw [← o.coe_toBasis_repr_apply, o.latticeEquiv_def, Basis.repr_restrictScalars_equivFun_symm,
    eq_intCast]

end

/-- The `ℤ`-span of an orthonormal basis is its own dual. -/
@[simp]
theorem dual_span_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    dual (span ℤ (Set.range b)) = span ℤ (Set.range b) := by
  classical
  have hb :
      BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b.toBasis = ⇑b := by
    rw [BilinForm.dualBasis_eq_iff]
    intro i j
    rw [innerₗ_apply_apply, OrthonormalBasis.coe_toBasis, b.inner_eq_ite]
    simp only [eq_comm]
  rw [← b.coe_toBasis, dual_span_basis, hb, b.coe_toBasis]

/-- The dual of the pullback of a lattice along a continuous linear equivalence `e` is the
pullback of the dual along the adjoint of `e⁻¹`. Read through images, the dual of `A L` is
`(A⁻¹)ᵀ L^∨` for a linear automorphism `A`. -/
@[simp]
theorem dual_comap_continuousLinearEquiv [CompleteSpace E] [CompleteSpace F] (L : Submodule ℤ E)
    (e : F ≃L[ℝ] E) :
    dual (ZLattice.comap ℝ L e.toLinearMap) =
      ZLattice.comap ℝ (dual L) (ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] F)).toLinearMap := by
  ext x
  simp only [mem_comap, mem_dual, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (e.symm y) (by simpa using hy)
    exact ⟨m, by rwa [ContinuousLinearMap.adjoint_inner_left]⟩
  · obtain ⟨m, hm⟩ := h (e z) hz
    exact ⟨m, by simpa [ContinuousLinearMap.adjoint_inner_left] using hm⟩

section Subspace

variable (K : Submodule ℝ E)

end Subspace

section FiniteDimensional

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

instance : DiscreteTopology (dual L) := by
  obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
  rw [dual_span_basis]
  infer_instance

instance : IsZLattice ℝ (dual L) where
  span_top := by
    obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
    rw [dual_span_basis]
    exact ZSpan.span_top _

end FiniteDimensional

section RealSpan

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

end RealSpan

section Span

open scoped Pointwise

variable {L : Submodule ℤ E}

end Span

end ZLattice
