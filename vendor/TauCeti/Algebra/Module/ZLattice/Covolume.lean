/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Module/ZLattice/Covolume.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.LinearAlgebra.Matrix.BilinearForm

import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
public import Mathlib.GroupTheory.Commensurable
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# The covolume of a lattice in an inner product space

In a finite-dimensional real inner product space, equipped with the volume measure of its inner
product, the square of the covolume of a `ℤ`-lattice is the determinant of the Gram matrix of any
of its `ℤ`-bases. This is the metric form of `ZLattice.covolume_eq_det`, which computes the
covolume in the coordinate space `ι → ℝ` as the absolute determinant of a basis.

The Gram determinant is computed from inner products alone, so this identity expresses the
covolume, a measure-theoretic invariant of the lattice, through the metric data of any of its
bases. In particular the covolume does not depend on a choice of coordinates, and two lattices
with the same Gram matrix in some bases have the same covolume.

The covolume of the dual lattice `L^∨ = ZLattice.dual L` is the inverse of the covolume of `L`
(`ZLattice.covolume_dual`). This is the inner-product case, in an orthonormal basis, of the
covolume formula `LinearMap.BilinForm.covolume_dualSubmodule_mul_covolume` for a general
bilinear form. The same holds in lower rank: a discrete subgroup `L` is a full lattice
in its real span `W`, and `L^∨ ∩ W`, its dual inside `W`, has the reciprocal covolume for the volume
of `W` (`ZLattice.covolume_comap_dual_span`).

Independently of any inner product, pulling a full lattice back along a continuous linear
automorphism `A` of a finite-dimensional real normed space divides its covolume by `|det A|`, for
every Haar measure (`ZLattice.covolume_comap_continuousLinearEquiv`). Since Mathlib writes the
image `A L` as the pullback `ZLattice.comap ℝ L A⁻¹`, this says `covolume (A L) = |det A| *
covolume L`. Likewise, the image of a set `s` under the coordinates of any `ℤ`-basis of `L` has
Lebesgue measure `μ s / covolume L μ` for every Haar measure `μ`
(`ZLattice.volume_image_eq_measure_div_covolume`): the coordinates carry `μ` to `covolume L μ` times
Lebesgue measure. This reduces volume estimates for `L` to estimates for `ℤⁿ ⊆ ℝⁿ`.

The covolume is antitone in the lattice: a full sublattice has covolume at least that of the
ambient lattice, for every Haar measure (`ZLattice.covolume_le_covolume_of_le`). Applied to the
`ℤ`-span of a real basis `b` made of lattice vectors, this bounds the covolume of a full lattice by
the volume of the parallelepiped of `b`; in an inner product space that volume is `|det_o b|` for
any orthonormal basis `o` (`ZLattice.covolume_le_abs_det`). This is the covolume bound in the lower
half of Minkowski's second theorem, where `b` attains the successive minima but need not be a
`ℤ`-basis.

Mathlib's asymptotic lattice-point count `ZLattice.covolume.tendsto_card_le_div''`, applied to the
dilates of the unit ball, shows that a full lattice in a real normed space of dimension `n` has
`O(R^n)` points in the ball of radius `R` (`ZLattice.ncard_closedBall_inter_isBigO`).

## Main results

* `ZLattice.covolume_nonneg`: the covolume of any `ℤ`-submodule is nonnegative.
* `ZLattice.covolume_sq_eq_det_gram`: `covolume L ^ 2` is the determinant of the Gram matrix of
  any `ℤ`-basis of `L`.
* `ZLattice.covolume_span_sq_eq_det_gram`: in particular `covolume (span ℤ (range b)) ^ 2` is the
  Gram determinant of the basis `b` of the ambient space.
* `ZLattice.covolume_dual`: `covolume L^∨ = (covolume L)⁻¹`.
* `ZLattice.covolume_comap_dual_span`: for a discrete subgroup `L` with real span `W`, the
  covolumes of `L^∨ ∩ W` and `L` in `W` are reciprocal.
* `ZLattice.covolume_comap_continuousLinearEquiv`: the covolume of the pullback of `L` along a
  continuous linear automorphism `A` is `|det A|⁻¹ * covolume L`.
* `ZLattice.volume_image_eq_measure_div_covolume`: the image of `s` under the coordinates of a
  `ℤ`-basis of `L` has Lebesgue measure `μ s / covolume L μ`.
* `ZLattice.covolume_le_covolume_of_le`: a full sublattice `L₁ ≤ L₂` has
  `covolume L₂ μ ≤ covolume L₁ μ`.
* `ZLattice.covolume_le_abs_det_mul_measureReal`: a real basis `b` of lattice vectors has
  `covolume L μ ≤ |det_{b₀} b| * μ.real (fundamentalDomain b₀)` for any Haar measure `μ` and any
  real basis `b₀`.
* `ZLattice.covolume_le_abs_det`: a real basis `b` of lattice vectors has `covolume L ≤ |det_o b|`
  for any orthonormal basis `o`.
* `ZLattice.ncard_closedBall_inter_isBigO`: a full lattice has `O(R^n)` points in the ball of
  radius `R`.
* `Submodule.instVAddInvariantMeasure`: translation by a `ℤ`-submodule preserves any
  left-invariant measure.

## References

* J.-H. Evertse, *Geometry of Numbers*, §2.3, lower-bound proof of Theorem 2.9,
  printed p.27: <https://pub.math.leidenuniv.nl/~evertsejh/dio19-2.pdf>. This is the source of
  `ZLattice.covolume_le_covolume_of_le` and `ZLattice.covolume_le_abs_det`.
-/

public section

open Asymptotics Filter Metric Module MeasureTheory Submodule
open LinearMap (BilinForm)

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pulling a full lattice back along a continuous linear automorphism `A` divides its covolume
by `|det A|`, for any Haar measure. Read through images, `covolume (A L) = |det A| * covolume L`.
Mathlib's `ZLattice.covolume_comap` is the measure-preserving case. -/
theorem _root_.ZLattice.covolume_comap_continuousLinearEquiv (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (A : E ≃L[ℝ] E) (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] :
    ZLattice.covolume (ZLattice.comap ℝ L A.toLinearMap) μ =
      |A.toLinearMap.det|⁻¹ * ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  -- The fundamental domain of the pulled-back basis is the image of that of `b` under `A⁻¹`.
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ
      (ZLattice.isAddFundamentalDomain b μ),
    ZLattice.covolume_eq_measure_fundamentalDomain _ μ
      (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L A.toLinearEquiv) μ),
    Basis.ofZLatticeBasis_comap, ← ZSpan.map_fundamentalDomain, measureReal_def, measureReal_def]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, Measure.addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.det_coe_symm, abs_inv]

end NormedSpace

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Growth

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The fundamental parallelepiped of an orthonormal basis has volume `1`. -/
@[simp]
theorem _root_.OrthonormalBasis.volume_fundamentalDomain {ι : Type*} [Fintype ι]
    (o : OrthonormalBasis ι ℝ E) : volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
    OrthonormalBasis.coe_toBasis, o.volume_parallelepiped]

/-- The fundamental parallelepiped of an orthonormal basis has real volume `1`. -/
@[simp]
theorem _root_.OrthonormalBasis.volume_real_fundamentalDomain {ι : Type*} [Fintype ι]
    (o : OrthonormalBasis ι ℝ E) : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  simp [measureReal_def]

/-- The covolume of the dual of a full lattice is the inverse of the covolume of the lattice. -/
@[simp]
theorem _root_.ZLattice.covolume_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (ZLattice.dual L) = (ZLattice.covolume L)⁻¹ := by
  classical
  -- The covolume of `L^∨ = L^⊥` for the inner product, computed in an orthonormal basis: its
  -- fundamental domain has volume one and the Gram matrix of the inner product in it is `1`.
  let o := stdOrthonormalBasis ℝ E
  have h := BilinForm.covolume_dualSubmodule_mul_covolume (innerₗ E) nondegenerate_inner L volume
    o.toBasis
  rw [o.volume_real_fundamentalDomain, BilinForm.toMatrix_innerₗ_orthonormalBasis, Matrix.det_one,
    abs_one, one_pow, div_one, ← ZLattice.dual_def] at h
  exact eq_inv_of_mul_eq_one_left h

end InnerProductSpace

end TauCeti
