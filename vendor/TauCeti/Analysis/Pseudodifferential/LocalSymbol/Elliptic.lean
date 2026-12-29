/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/LocalSymbol/Elliptic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Principal

/-!
# Elliptic classical symbols on an open set

For an open set `U ⊆ ℝⁿ` of positions, a homogeneous symbol `a` on `U`
(`TauCeti.LocalHomogeneousSymbol`) is *elliptic* when its value `a (x, ξ)` is invertible at every
position `x ∈ U` and every nonzero frequency `ξ`; a classical symbol on `U`
(`TauCeti.LocalClassicalSymbol`) is elliptic when its principal symbol is. This is the ellipticity
of a classical pseudodifferential operator read in a chart of a manifold, and the pointwise inverse
of its principal symbol is the leading term of a local parametrix. Nothing is asked of positions
outside `U`, so the restriction to `U` of a symbol on `ℝⁿ` can be elliptic on `U` without being
elliptic on `ℝⁿ`.

* `TauCeti.LocalHomogeneousSymbol.IsElliptic` and `TauCeti.LocalClassicalSymbol.IsElliptic`:
  ellipticity on `U`; it passes to smaller open sets (`IsElliptic.restrict`) and to pointwise
  compositions (`IsElliptic.comp`), the restriction of a
  classical symbol on `ℝⁿ` to `U` is elliptic exactly when its principal symbol is invertible over
  `U` (`TauCeti.ClassicalSymbol.isElliptic_restrict_iff`), and over `U = ℝⁿ` it is the
  ellipticity of `TauCeti.ClassicalSymbol`.
* `TauCeti.HomogeneousSymbol.eventually_forall_isInvertible_coefficient`: invertibility of a
  homogeneous symbol on `ℝⁿ` at every nonzero frequency is an open condition on the position. For
  a family of homogeneous symbols whose coefficients are jointly continuous in a parameter, it is
  an open condition on the parameter and the position together
  (`TauCeti.HomogeneousSymbol.eventually_forall_isInvertible_coefficient_of_continuousOn`).
* `TauCeti.LocalClassicalSymbol.isElliptic_add_iff`: ellipticity does not see terms of order
  `m - 1`.
* `TauCeti.LocalHomogeneousSymbol.inverse`: for an elliptic `a` of degree `m` on `U` with a
  complete source space, the homogeneous symbol `(x, ξ) ↦ a (x, ξ)⁻¹` of degree `-m` on `U`. It is
  the unique left or right inverse of `a` over `U` (`eq_inverse_of_comp_eq_id_left`,
  `eq_inverse_of_comp_eq_id_right`), and it commutes with restriction to smaller open sets and with
  the restriction of homogeneous symbols on `ℝⁿ`.
* `TauCeti.LocalClassicalSymbol.existsUnique_inversePrincipalSymbol`: the principal symbol of an
  elliptic classical symbol on `U` has a unique two-sided inverse over `U` at nonzero frequencies
  that is a homogeneous symbol of degree `-m` on `U`.
* `TauCeti.LocalClassicalSymbol.IsElliptic.finrank_eq`: in positive dimension, ellipticity on a
  nonempty open set forces the two fibres to have the same dimension.
* `TauCeti.LocalClassicalSymbol.IsElliptic.exists_isInvertible_and_norm_inverse_le`: on every
  compact set `K ⊆ U` the full symbol `a(x, ξ)` is invertible at large frequencies, with
  `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`, so a symbol on `ℝⁿ` that agrees with `a` on `K` is elliptic there in
  the sense of `TauCeti.Symbol.IsEllipticOn`
  (`TauCeti.LocalClassicalSymbol.IsElliptic.exists_isEllipticOn`).
* `TauCeti.LocalClassicalSymbol.IsElliptic.exists_eventually_comp_eq_id`: a symbol on `ℝⁿ` that
  agrees with `a` near a position `x ∈ U` has an inverse symbol of order `-m` at large frequencies
  near `x`. A cut-off extension of `a` is elliptic only where the cutoff is `1`, so this is the
  form in which the elliptic regularity of an operator read in a chart is proved
  (`TauCeti.LocalClassicalSymbol.IsElliptic.isLocallySobolevAt_of_quantizeDistribution`).
* `TauCeti.ClassicalSymbol.exists_isEllipticOn_of_isElliptic_restrict`,
  `TauCeti.ClassicalSymbol.exists_comp_eq_id_of_isElliptic_restrict`: if the restriction of a
  classical symbol on `ℝⁿ` to `U` is elliptic, the symbol is elliptic at large frequencies over
  each compact `K ⊆ U` and has an inverse symbol of order `-m` there near `K`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.1)–(4.6).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace TauCeti

variable {n : ℕ}

namespace LocalHomogeneousSymbol

variable {U U' : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### Elliptic homogeneous symbols on `U` -/

section IsElliptic

/-- A homogeneous symbol on `U` is *elliptic* if its value at every position of `U` and every
nonzero frequency is an invertible continuous linear map. -/
def IsElliptic (a : LocalHomogeneousSymbol U V W m) : Prop :=
  ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → (a.coefficient (x, ξ)).IsInvertible

end IsElliptic

/-! ### The inverse of an elliptic homogeneous symbol on `U` -/

section Inverse

variable [CompleteSpace V] (a : LocalHomogeneousSymbol U V W m) (ha : a.IsElliptic)

/-- The inverse `(x, ξ) ↦ a (x, ξ)⁻¹` of an elliptic homogeneous symbol `a` of degree `m` on `U`,
a homogeneous symbol of degree `-m` on `U`. -/
def inverse (a : LocalHomogeneousSymbol U V W m) (ha : a.IsElliptic) :
    LocalHomogeneousSymbol U W V (-m) where
  coefficient p := (a.coefficient p).inverse
  coefficient_of_notMem x hx ξ := by simp [a.coefficient_of_notMem x hx ξ]
  zero_covector x := by simp
  contDiffOn_coefficient := a.contDiffOn_coefficient.clm_inverse fun p hp => ha p.1 hp.1 p.2 hp.2
  homogeneous x ξ t ht := by
    rw [a.homogeneous x ξ t ht, ContinuousLinearMap.inverse_smul_of_isScalarTower,
      Real.rpow_neg ht.le]

end Inverse

end LocalHomogeneousSymbol

namespace HomogeneousSymbol

variable {U : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- The restriction of a homogeneous symbol on `ℝⁿ` to `U` is elliptic exactly when the symbol is
invertible at every position of `U` and every nonzero frequency. -/
theorem isElliptic_restrict_iff
    {a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m} :
    (restrict U a).IsElliptic ↔ ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → (a.coefficient (x, ξ)).IsInvertible := by
  refine forall₂_congr fun x hx => ?_
  simp only [coefficient_restrict_of_mem a hx]

/-- **Invertibility is an open condition in the parameter and the position.** Let `y ↦ a y` be a
family of homogeneous symbols on `ℝⁿ`, indexed by a topological space `Y`, whose coefficient
`(y, x, ξ) ↦ (a y)(x, ξ)` is jointly continuous at nonzero frequencies. If `a y₀` is invertible at
the position `x` at every nonzero frequency, then `a y` is invertible at the position `x'` at every
nonzero frequency for all `(y, x')` near `(y₀, x)`: by homogeneity it suffices to look at the
compact unit sphere of frequencies. -/
theorem eventually_forall_isInvertible_coefficient_of_continuousOn [CompleteSpace V]
    {Y : Type*} [TopologicalSpace Y]
    {a : Y → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m}
    (hc : ContinuousOn (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
      (a p.1).coefficient p.2) (univ ×ˢ {p | p.2 ≠ 0}))
    {y₀ : Y} {x : CoordinateSpace n}
    (ha : ∀ ξ, ξ ≠ 0 → ((a y₀).coefficient (x, ξ)).IsInvertible) :
    ∀ᶠ q in 𝓝 (y₀, x), ∀ ξ, ξ ≠ 0 → ((a q.1).coefficient (q.2, ξ)).IsInvertible := by
  -- `a y` is invertible at `(x', ξ)` for `(y, x')` near `(y₀, x)` and `‖ξ‖ = 1`.
  have hS : ∀ᶠ q in 𝓝 (y₀, x), ∀ ξ ∈ Metric.sphere (0 : CoordinateSpace n) 1,
      ((a q.1).coefficient (q.2, ξ)).IsInvertible := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun ξ hξ ↦ ?_
    have hξ0 : ξ ≠ 0 := Metric.ne_of_mem_sphere hξ one_ne_zero
    have hcont : ContinuousAt (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
        (a p.1).coefficient p.2) (y₀, (x, ξ)) :=
      hc.continuousAt (prod_mem_nhds Filter.univ_mem
        ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hξ0))
    have hcont' := ContinuousAt.comp (x := ((y₀, x), ξ)) hcont
      (f := fun z : (Y × CoordinateSpace n) × CoordinateSpace n ↦ (z.1.1, (z.1.2, z.2)))
      (by fun_prop : Continuous _).continuousAt
    exact hcont'.eventually (ha ξ hξ0).eventually_nhds
  -- By homogeneity it is invertible at every nonzero frequency.
  filter_upwards [hS] with q hq ξ hξ
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hscal : (a q.1).coefficient (q.2, ξ) =
      ((‖ξ‖ ^ m : ℝ) : ℂ) • (a q.1).coefficient (q.2, ‖ξ‖⁻¹ • ξ) := by
    rw [Complex.coe_smul, ← (a q.1).homogeneous q.2 _ _ hn, smul_inv_smul₀ hn.ne']
  rw [hscal, ContinuousLinearMap.isInvertible_smul_iff
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hn m).ne')]
  exact hq _ (by simp [norm_smul, hn.ne'])

/-- **Invertibility is an open condition in the position.** If a homogeneous symbol on `ℝⁿ` is
invertible at a position `x` at every nonzero frequency, then so it is at every position near `x`.
This is `TauCeti.HomogeneousSymbol.eventually_forall_isInvertible_coefficient_of_continuousOn` for
the constant family. -/
theorem eventually_forall_isInvertible_coefficient [CompleteSpace V]
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) {x : CoordinateSpace n}
    (ha : ∀ ξ, ξ ≠ 0 → (a.coefficient (x, ξ)).IsInvertible) :
    ∀ᶠ y in 𝓝 x, ∀ ξ, ξ ≠ 0 → (a.coefficient (y, ξ)).IsInvertible :=
  ((Continuous.prodMk_right ()).continuousAt.eventually
    (eventually_forall_isInvertible_coefficient_of_continuousOn (a := fun _ : Unit ↦ a)
      (a.continuousOn_coefficient.comp continuousOn_snd fun _ hp ↦ hp.2) ha) :)

end HomogeneousSymbol

namespace LocalClassicalSymbol

variable {U U' : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### Elliptic classical symbols on `U` -/

/-- A classical symbol on `U` is *elliptic* if its principal symbol is: its value at every position
of `U` and every nonzero frequency is an invertible continuous linear map. -/
def IsElliptic (a : LocalClassicalSymbol U V W m) : Prop :=
  a.principal.IsElliptic

/-- Ellipticity of a classical symbol on `U` is ellipticity of its principal symbol, whose
pointwise inverse is then `TauCeti.LocalHomogeneousSymbol.inverse`. -/
theorem isElliptic_def {a : LocalClassicalSymbol U V W m} :
    a.IsElliptic ↔ a.principal.IsElliptic :=
  Iff.rfl

/-- A classical symbol on `U` is elliptic when its principal symbol is invertible at every position
of `U` and every nonzero frequency. -/
theorem isElliptic_iff {a : LocalClassicalSymbol U V W m} :
    a.IsElliptic ↔ ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → (a.principal.coefficient (x, ξ)).IsInvertible :=
  Iff.rfl

/-- **Invertibility of an elliptic symbol at large frequencies.** On every compact set `K ⊆ U` of
positions, the full symbol `a(x, ξ)` of an elliptic classical symbol of order `m` on `U` is
invertible at all frequencies of norm at least some radius `R`, with `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`. -/
theorem IsElliptic.exists_isInvertible_and_norm_inverse_le [CompleteSpace V]
    {a : LocalClassicalSymbol U V W m} (ha : a.IsElliptic) {K : Set (CoordinateSpace n)}
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ R C : ℝ, ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ → (a.toLocalSymbol.coefficient (x, ξ)).IsInvertible ∧
      ‖(a.toLocalSymbol.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) := by
  -- Near `K`, `a` agrees with its cut-off extension `ψ a` to `ℝⁿ`, for a cutoff `ψ = 1` on `K`.
  obtain ⟨ψ, hψ, -, hψ1, -, hψU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one U.isOpen hKU
  have hψK (x : CoordinateSpace n) (hx : x ∈ K) : ψ x = 1 := (hψ1 x hx).self_of_nhds
  -- On `K`, the inverse of the principal symbol is the cut-off extension of the local inverse
  -- for `‖ξ‖ ≥ 2`, which is bounded by `C₀ ⟨ξ⟩^(-m)`.
  obtain ⟨C₀, hC₀⟩ := (HomogeneousSymbol.cutoffSymbol default (LocalHomogeneousSymbol.extend ψ
    hψ hψU (a.principal.inverse ha))).exists_norm_coefficient_le K hK
  obtain ⟨R, C, h⟩ := (extend ψ hψ hψU a).exists_isInvertible_and_norm_inverse_le_of_principal hK
    (Γ := Set.univ) (C₀ := C₀) fun x hx ξ _ h2 ↦ by
      have hM := hC₀ x hx ξ
      rw [HomogeneousSymbol.coefficient_cutoffSymbol_of_two_le_norm _ _ h2] at hM
      simp only [principal_extend, LocalHomogeneousSymbol.coefficient_extend, hψK x hx,
        one_smul] at hM ⊢
      exact ⟨isElliptic_iff.1 ha x (hKU hx) ξ (norm_pos_iff.1 (by linarith)), hM⟩
  refine ⟨R, C, fun x hx ξ hξ ↦ ?_⟩
  simpa [LocalSymbol.coefficient_extend, hψK x hx] using h x hx ξ (Set.mem_univ ξ) hξ

/-- **Ellipticity on compact sets of positions.** If a symbol `p` on `ℝⁿ` agrees with an elliptic
classical symbol `a` on `U` at the positions of a compact set `K ⊆ U`, for instance a cut-off
extension of `a` by a cutoff equal to `1` on `K`, then `p` is elliptic on `K` at the frequencies of
norm at least some radius `R`, in the sense of `TauCeti.Symbol.IsEllipticOn`. -/
theorem IsElliptic.exists_isEllipticOn [CompleteSpace V] {a : LocalClassicalSymbol U V W m}
    (ha : a.IsElliptic) {K : Set (CoordinateSpace n)} (hKU : K ⊆ U) (hK : IsCompact K)
    {p : Symbol n V W m}
    (hpa : ∀ x ∈ K, ∀ ξ, p.coefficient (x, ξ) = a.toLocalSymbol.coefficient (x, ξ)) :
    ∃ R, p.IsEllipticOn {q | q.1 ∈ K ∧ R ≤ ‖q.2‖} := by
  obtain ⟨R, C, hC⟩ := ha.exists_isInvertible_and_norm_inverse_le hKU hK
  refine ⟨R, Symbol.isEllipticOn_iff.2 fun _ _ ↦ ⟨C, fun ⟨x, ξ⟩ hq _ ↦ ?_⟩⟩
  rw [hpa x hq.1 ξ]
  exact hC x hq.1 ξ hq.2

/-- **Local inverse symbols.** If a symbol `p` on `ℝⁿ` agrees near a position `x ∈ U` with an
elliptic classical symbol `a` on `U`, then a symbol of order `-m` on `ℝⁿ` inverts `p` on both
sides at all large frequencies and all positions near `x`. This inverts an operator on a manifold,
read in a chart through a cut-off extension of its symbol, near the points where the cutoff is
`1`. -/
theorem IsElliptic.exists_eventually_comp_eq_id [CompleteSpace V]
    {a : LocalClassicalSymbol U V W m} (ha : a.IsElliptic) {p : Symbol n V W m}
    {x : CoordinateSpace n} (hx : x ∈ U)
    (hpa : ∀ᶠ y in 𝓝 x, ∀ ξ, p.coefficient (y, ξ) = a.toLocalSymbol.coefficient (y, ξ)) :
    ∃ (e : Symbol n W V (-m)) (R : ℝ), ∀ᶠ y in 𝓝 x, ∀ ξ, R ≤ ‖ξ‖ →
      e.coefficient (y, ξ) ∘L p.coefficient (y, ξ) = .id ℂ V ∧
        p.coefficient (y, ξ) ∘L e.coefficient (y, ξ) = .id ℂ W := by
  -- A closed ball `K` around `x`, inside `U`, on which `p = a`; `p` is elliptic on `K`.
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (U.isOpen.mem_nhds hx) hpa)
  have hK : Metric.closedBall x (δ / 2) ⊆ _ :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδU
  obtain ⟨R, hR⟩ := ha.exists_isEllipticOn (fun y hy ↦ (hK hy).1) (isCompact_closedBall x _)
    fun y hy ↦ (hK hy).2
  have hKx : Metric.closedBall x (δ / 2) ∈ 𝓝ˢ {x} := by
    rw [nhdsSet_singleton]
    exact Metric.closedBall_mem_nhds x (half_pos hδ)
  simpa [nhdsSet_singleton] using
    (Symbol.exists_mem_nhdsSet_isEllipticOn_iff isCompact_singleton).1 ⟨_, hKx, R, hR⟩

end LocalClassicalSymbol

namespace ClassicalSymbol

variable {U : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- The restriction of a classical symbol on `ℝⁿ` to `U` is elliptic exactly when its principal
symbol is invertible at every position of `U` and every nonzero frequency. -/
theorem isElliptic_restrict_iff {a : ClassicalSymbol n V W m} :
    (restrict U a).IsElliptic ↔
      ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → (a.principal.coefficient (x, ξ)).IsInvertible := by
  rw [LocalClassicalSymbol.isElliptic_def, principal_restrict,
    HomogeneousSymbol.isElliptic_restrict_iff]

end ClassicalSymbol

end TauCeti
