/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Instances/HopfManifold.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Algebra.Module.Torsion.Free.Basic
public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.Instances.NonzeroVectors
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Hopf manifolds

For a unit `c` of a nontrivially normed field `𝕜` and a normed space `E` over `𝕜`, the
**Hopf manifold** `TauCeti.HopfManifold E c` is the orbit space of the nonzero vectors of `E` under
the group `⟨c⟩ = Subgroup.zpowers c` of dilations `v ↦ cᵏ v`, `k ∈ ℤ`. The group acts through
Mathlib's action of `𝕜ˣ` on nonzero vectors, by analytic maps
(`TauCeti.instContMDiffConstSMulNonZero` and `SetLike.contMDiffConstSMul`) and freely
(`Units.isCancelSMul_nonZero`).

When `‖c‖ ≠ 1` the action is properly discontinuous
(`TauCeti.HopfManifold.instProperlyDiscontinuousSMul`): `log ‖cᵏ v‖ - log ‖v‖ = k log ‖c‖`, so
only finitely many dilations move a compact set of nonzero vectors to meet another one. Hence, for
nontrivial locally compact `E`, `MulAction.instIsManifoldQuotient` makes the Hopf manifold a
Hausdorff analytic manifold modelled on `E`, with the orbit projection `TauCeti.HopfManifold.mk`
an analytic local diffeomorphism. If `E` is proper, for instance finite-dimensional over `ℝ` or
`ℂ`, the Hopf manifold is compact: every orbit meets the closed annulus `1 ≤ ‖v‖ ≤ ‖c‖` when
`1 < ‖c‖` (`Units.exists_zpow_smul_mem_annulus`).

The hypothesis `‖c‖ ≠ 1` cannot be dropped. If `‖c‖ = 1` the dilations preserve the norm, which
then descends to an unbounded continuous function on the quotient, so the quotient is not compact;
if moreover `c` has infinite order, such as `c = exp i` in `ℂ`, the action is not properly
discontinuous. The hypothesis is supplied to instance search as `Fact (‖(c : 𝕜)‖ ≠ 1)`.

For a real dilation factor `r > 1`, polar coordinates `[v] ↦ (log ‖v‖ mod log r, v / ‖v‖)`
identify the Hopf manifold of a proper real or complex normed space `E` with the product of the
circle `ℝ / (log r) ℤ` and the unit sphere of `E`
(`TauCeti.HopfManifold.homeomorphAddCircleProdSphere`). Over `𝕜 = ℂ` the Hopf manifold of a
nontrivial `E` is connected. So with `E = ℂⁿ` and `‖c‖ ≠ 1` it is a compact connected complex
manifold of dimension `n`, and for a real factor `c = r > 1` it is homeomorphic to `S¹ × S²ⁿ⁻¹`.
For other `c` this homeomorphism is not proved here.

The **primary Hopf surface** `TauCeti.HopfSurface` is the case `E = ℂ²`, `c = 2`. It is the
standard example of a compact complex surface that is not Kähler: its first Betti number `1` is
odd, and its Hodge numbers `h^(1,0) = 0` and `h^(0,1) = 1` differ. This file constructs the surface
and its topology; those cohomological invariants are not computed here.

## Main definitions

* `TauCeti.HopfManifold E c`: the orbit space of the nonzero vectors of `E` under `⟨c⟩`.
* `TauCeti.HopfManifold.mk`: the orbit projection.
* `TauCeti.HopfManifold.homeomorphAddCircleProdSphere`: for a real dilation factor `r > 1`, the
  homeomorphism with the product of a circle and the unit sphere.
* `TauCeti.HopfSurface`: the primary Hopf surface `(ℂ² ∖ {0}) / (z ↦ 2z)`.

## Main results

* `TauCeti.HopfManifold.instProperlyDiscontinuousSMul`: for `‖c‖ ≠ 1` the dilations act properly
  discontinuously on the nonzero vectors.
* `TauCeti.HopfManifold.mk_eq_mk_iff`: two nonzero vectors have the same image exactly when they
  differ by a power of `c`.
* `TauCeti.HopfManifold.isLocalDiffeomorph_mk`, `TauCeti.HopfManifold.mdifferentiable_mk`: the
  orbit projection is an analytic local diffeomorphism; over `ℂ` it is a local biholomorphism.
* `TauCeti.HopfManifold.instCompactSpace`: for proper `E` the Hopf manifold is compact.
* `TauCeti.HopfManifold.instConnectedSpace`: over `ℂ` it is connected.
* `TauCeti.HopfSurface.homeomorphAddCircleProdSphere`: the primary Hopf surface is homeomorphic
  to `S¹ × S³`.

## References

* H. Hopf, *Zur Topologie der komplexen Mannigfaltigkeiten*, Studies and Essays presented to
  R. Courant, Interscience, 1948, 167–185.
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Example 2.1.4 (the Hopf
  manifold `(ℂⁿ ∖ {0}) / ℤ` as a compact complex manifold diffeomorphic to `S¹ × S²ⁿ⁻¹`).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (4.7) (the Hopf
  surface is not Kähler).
-/

public noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

variable (E) in
/-- The **Hopf manifold** of `E` and a unit `c` of `𝕜`: the orbit space of the nonzero vectors
of `E` under the group `⟨c⟩ = Subgroup.zpowers c` of dilations `v ↦ cᵏ v`. For `‖c‖ ≠ 1` and
nontrivial locally compact `E` it is an analytic manifold modelled on `E`; for `E = ℂⁿ` it is a
compact complex manifold. -/
abbrev HopfManifold (c : 𝕜ˣ) : Type _ :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers c) {v : E // v ≠ 0}

namespace HopfManifold

variable {c : 𝕜ˣ}

/-- For `‖c‖ ≠ 1` the powers of `c` act properly discontinuously on the nonzero vectors: only
finitely many of them move a compact set of nonzero vectors to meet another compact set. -/
instance instProperlyDiscontinuousSMul [Fact (‖(c : 𝕜)‖ ≠ 1)] :
    ProperlyDiscontinuousSMul (Subgroup.zpowers c) {v : E // v ≠ 0} where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨d, hd, hdc⟩ := exists_one_lt_norm_zpowers_eq (Fact.out : ‖(c : 𝕜)‖ ≠ 1)
    -- The logarithmic ratio of norms is continuous, so it is bounded on `L × K`.
    let ψ : {v : E // v ≠ 0} × {v : E // v ≠ 0} → ℝ :=
      fun p ↦ Real.log ‖(p.1 : E)‖ - Real.log ‖(p.2 : E)‖
    have hψ : Continuous ψ := by
      refine .sub (.log (by fun_prop) fun p ↦ norm_ne_zero_iff.mpr p.1.property)
        (.log (by fun_prop) fun p ↦ norm_ne_zero_iff.mpr p.2.property)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ((hL.prod hK).image hψ).isBounded
    have hlog : 0 < Real.log ‖(d : 𝕜)‖ := Real.log_pos hd
    let φ : ℤ → Subgroup.zpowers c := fun k ↦ ⟨d ^ k, hdc ▸ zpow_mem (Subgroup.mem_zpowers d) k⟩
    -- Only finitely many integers `k` have `|k log ‖d‖| ≤ C`.
    have hfin : {k : ℤ | (k : ℝ) ∈ closedBall 0 (C / Real.log ‖(d : 𝕜)‖)}.Finite :=
      tendsto_cofinite_cocompact_iff.mp Int.tendsto_coe_cofinite _ (isCompact_closedBall _ _)
    refine (hfin.image φ).subset fun g hg ↦ ?_
    obtain ⟨_, ⟨v, hv, rfl⟩, hgv⟩ := hg
    obtain ⟨k, hk⟩ :=
      Subgroup.mem_zpowers_iff.mp (hdc.symm ▸ g.property : (g : 𝕜ˣ) ∈ Subgroup.zpowers d)
    refine ⟨k, ?_, Subtype.ext hk⟩
    have hnorm : ‖((g • v : {v : E // v ≠ 0}) : E)‖ = ‖(d : 𝕜)‖ ^ k * ‖(v : E)‖ := by
      rw [Subgroup.smul_def, ← hk, Units.norm_coe_zpow_smul]
    have hψv : ψ (g • v, v) = k * Real.log ‖(d : 𝕜)‖ := by
      simp only [ψ, hnorm]
      rw [Real.log_mul (zpow_ne_zero _ (by positivity)) (norm_ne_zero_iff.mpr v.property),
        Real.log_zpow]
      ring
    have hCk := hC _ ⟨(g • v, v), ⟨hgv, hv⟩, rfl⟩
    rw [hψv, Real.norm_eq_abs, abs_mul, abs_of_pos hlog, ← le_div_iff₀ hlog] at hCk
    simpa using hCk

variable (E c) in
/-- The orbit projection from the nonzero vectors of `E` onto the Hopf manifold. -/
abbrev mk : {v : E // v ≠ 0} → HopfManifold E c := Quotient.mk _

/-- Every point of the Hopf manifold is the image of a nonzero vector. -/
theorem mk_surjective : Function.Surjective (mk E c) := Quotient.mk_surjective

/-- Two nonzero vectors have the same image in the Hopf manifold exactly when they differ by a
power of `c`. -/
theorem mk_eq_mk_iff {v w : {v : E // v ≠ 0}} : mk E c v = mk E c w ↔ ∃ k : ℤ, c ^ k • w = v := by
  rw [mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨c ^ k, zpow_mem (Subgroup.mem_zpowers c) k⟩, rfl⟩

/-- Dilating a nonzero vector by a power of `c` does not change its image in the Hopf
manifold. -/
@[simp]
theorem mk_zpow_smul (k : ℤ) (v : {v : E // v ≠ 0}) : mk E c (c ^ k • v) = mk E c v :=
  mk_eq_mk_iff.mpr ⟨k, rfl⟩

/-- The orbit projection is continuous. -/
@[fun_prop]
theorem continuous_mk : Continuous (mk E c) := continuous_quot_mk

variable [Nontrivial E] [LocallyCompactSpace E] [Fact (‖(c : 𝕜)‖ ≠ 1)]

/-- The orbit projection onto the Hopf manifold is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_mk {n : ℕ∞ω} : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) n (mk E c) :=
  isLocalDiffeomorph_quotientMk

omit [Nontrivial E] [LocallyCompactSpace E] in
/-- For proper `E`, for instance finite-dimensional `E` over `ℝ` or `ℂ`, the Hopf manifold is
compact: it is the image of a closed annulus. -/
instance instCompactSpace [ProperSpace E] : CompactSpace (HopfManifold E c) := by
  obtain ⟨d, hd, hdc⟩ := exists_one_lt_norm_zpowers_eq (Fact.out : ‖(c : 𝕜)‖ ≠ 1)
  let A : Set {v : E // v ≠ 0} := {v | 1 ≤ ‖(v : E)‖ ∧ ‖(v : E)‖ ≤ ‖(d : 𝕜)‖}
  have hA : IsCompact A := by
    have himage : Subtype.val '' A = {v : E | 1 ≤ ‖v‖} ∩ closedBall 0 ‖(d : 𝕜)‖ := by
      ext v
      simp only [A, mem_image, mem_inter_iff, mem_closedBall, dist_zero_right]
      refine ⟨?_, fun hv ↦ ⟨⟨v, norm_pos_iff.mp (one_pos.trans_le hv.1)⟩, hv, rfl⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hw
    rw [Subtype.isCompact_iff, himage]
    exact (isCompact_closedBall 0 _).inter_left (isClosed_le continuous_const continuous_norm)
  have hA' : mk E c '' A = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨v, rfl⟩ := mk_surjective x
    obtain ⟨k, hk₁, hk₂⟩ := Units.exists_zpow_smul_mem_annulus hd v
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hdc ▸ zpow_mem (Subgroup.mem_zpowers d) k)
    exact ⟨d ^ k • v, ⟨hk₁, hk₂.le⟩, mk_eq_mk_iff.mpr ⟨j, by rw [hj]⟩⟩
  exact ⟨hA' ▸ hA.image continuous_mk⟩

omit [Nontrivial E] [LocallyCompactSpace E] [Fact (‖(c : 𝕜)‖ ≠ 1)] in
/-- The Hopf manifold of a space whose nonzero vectors are connected, for instance a nontrivial
complex normed space, is connected. -/
instance instConnectedSpace [ConnectedSpace {v : E // v ≠ 0}] :
    ConnectedSpace (HopfManifold E c) :=
  inferInstanceAs (ConnectedSpace (Quotient _))

end HopfManifold

namespace HopfManifold

section Polar

/-! ### Polar coordinates for a real dilation factor

For a real dilation factor `r > 1`, a nonzero vector `v` is determined by its direction
`v / ‖v‖` and the logarithm of its norm, and the dilation by `r` only translates `log ‖v‖` by
`log r`. So the Hopf manifold is the product of the circle `ℝ / (log r) ℤ` and the unit sphere.
Here `𝕜` is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, and `c` is the image of `r` in `𝕜`. -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {c : 𝕜ˣ}
  {r : ℝ}

variable [ProperSpace E]

end Polar

end HopfManifold

/-- The **primary Hopf surface** `(ℂ² ∖ {0}) / (z ↦ 2z)`, the Hopf manifold of
`EuclideanSpace ℂ (Fin 2)` and the dilation by `2`. It is a compact connected complex surface,
homeomorphic to `S¹ × S³` (`TauCeti.HopfSurface.homeomorphAddCircleProdSphere`). -/
abbrev HopfSurface : Type :=
  HopfManifold (EuclideanSpace ℂ (Fin 2)) (Units.mk0 (2 : ℂ) two_ne_zero)

/-- The dilation factor `2` of the primary Hopf surface does not have norm one. -/
instance HopfSurface.instFactNormNeOne : Fact (‖((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ)‖ ≠ 1) :=
  ⟨by norm_num⟩

end TauCeti
