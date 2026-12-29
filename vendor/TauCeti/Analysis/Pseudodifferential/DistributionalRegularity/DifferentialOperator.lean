/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/DistributionalRegularity/DifferentialOperator.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Distribution.WaveFrontSet.DifferentialOperator
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
import TauCeti.Analysis.Pseudodifferential.ProperSupport.Differential.System
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow
import TauCeti.LinearAlgebra.Matrix.OfReal
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.Sobolev.BesselPotential.Local
public import TauCeti.MeasureTheory.Function.Lp.One
public import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Elliptic regularity of Grothendieck differential operators and square systems on distributions

Let `D` be a differential operator of order at most `r` on `C^∞(ℝⁿ)` in Grothendieck's sense
(`TauCeti.differentialOperators`), acting on distributions `S : 𝓓'(Ω, ℂ)` by transposition,
`R : φ ↦ S (D φ)`. This file transfers the interior and microlocal elliptic regularity theorems of
`TauCeti.Analysis.Pseudodifferential.DistributionalRegularity` to such transposes and extends them
to square systems, which is the form in which differential operators between vector bundles enter
through their chart compressions.

## Scalar operators

In coordinates the transpose `R` of `S` by `D` is an operator `∑ i, g i ∂^(v i) S` with smooth real
coefficients and principal symbol `(-1) ^ r σ(D)`
(`Distribution.exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators`),
where `σ(D)(x, ⟪ξ, ·⟫)` is `TauCeti.smoothPrincipalSymbol`. If `D` is elliptic at `x`, meaning
`σ(D)(x, ⟪ξ, ·⟫) ≠ 0` for all `ξ ≠ 0`, then interior elliptic regularity holds on the `Lᵖ`
Bessel-potential scale `H^{s,p}` for `1 < p < ∞`, on `H^s`, on the Besov scale `B^s_{p,q}` for
`1 < p ≤ ∞` and `1 ≤ q ≤ ∞`, and on the Hölder spaces `C^{j,α}` for `0 < α < 1`
(`Distribution.IsLocallyMemSobolevAt.of_mem_differentialOperators` and its analogues). Microlocally,
if `σ(D)(x, ⟪ξ, ·⟫) ≠ 0` and `R` is microlocally `H^s` at `(x, ξ)`, then `S` is microlocally
`H^(s + r)` there (`Distribution.IsMicrolocallySobolevAt.of_mem_differentialOperators`), giving
`WF_(s + r)(S) ⊆ WF_s(R) ∪ Char(D)`
(`sobolevWaveFrontSet_subset_sobolevWaveFrontSet_union_of_mem_differentialOperators` in
`Distribution`).

## Square systems

For bundles of higher rank, chart compressions give **square systems**: distributions `S i` and
their transposes `R j : φ ↦ ∑ i, S i (D i j φ)` by differential operators `D i j` of order at most
`r`. Ellipticity of a system is invertibility of the matrix of principal symbols
`σ(D i j)(x, ⟪ξ, ·⟫)`, not nonvanishing of its entries, so the scalar statements do not apply entry
by entry:

* On `H^s` and `H^{s,p}` (`1 < p < ∞`), the cut-off `S i` are assembled into one distribution `U`
  with values in `EuclideanSpace ℂ ι`, and the coordinate expressions of the `D i j` into a
  differential system with matrix coefficients acting on `U`, whose components agree near `x` with
  the `R j`. On `H^s`, local elliptic regularity for differential systems
  (`vectorSobolevSingularSupport_inter_subset_sum_mapCLM_smulLeftCLM_iteratedLineDerivOp` in the
  namespace `Distribution`) applies to `U`. On `H^{s,p}`, the coefficients of the system are frozen
  away from `x` and cut off near `x` with matrix values, and interior regularity on `H^{r,p}` for
  matrix symbols elliptic above some radius applies to `U`, through the action of the cut-off system
  on `H^{r,p}` (`toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul` in the
  namespace `TauCeti.ClassicalSymbol`).
* Microlocally on `H^s`, and locally on the Besov scale `B^s_{p,q}` (`1 < p ≤ ∞`) and Hölder spaces
  `C^{j,α}` (`0 < α < 1`), the cofactor reduction
  (`Distribution.of_forall_mem_differentialOperators_of_scalar`) uses differential operators `C j k`
  of order at most `(N - 1) m` whose principal symbols form the adjugate matrix
  (`TauCeti.exists_smoothPrincipalSymbol_eq_adjugate`): `∑ j, D i j ∘ C j k` has principal symbol
  `det σ(D)` for `i = k` and lower order otherwise, so repeated applications of the scalar theorem
  raise the regularity of all the `S i` to `s + m` (using the Besov mapping property
  `Distribution.exists_forall_apply_eq_and_isLocallyMemBesovAt_of_mem_differentialOperators` on
  `B^s_{p,q}`).

## Main results

* `Distribution.exists_forall_apply_eq_and_isLocallyMemBesovAt_of_mem_differentialOperators`:
  transposes of differential operators of order at most `m` cost `m` orders of local Besov
  regularity.
* `Distribution.IsLocallyMemSobolevAt.of_mem_differentialOperators`,
  `Distribution.IsLocallySobolevAt.of_mem_differentialOperators`,
  `Distribution.IsLocallyMemBesovAt.of_mem_differentialOperators`,
  `Distribution.IsLocallyCkHolderAt.of_mem_differentialOperators`: interior elliptic regularity on
  `H^{s,p}`, `H^s`, `B^s_{p,q}`, and `C^{j,α}` for transposes of differential operators in
  Grothendieck's sense.
* `Distribution.IsMicrolocallySobolevAt.of_mem_differentialOperators` and
  `sobolevWaveFrontSet_subset_sobolevWaveFrontSet_union_of_mem_differentialOperators` in the
  namespace `Distribution`: microlocal elliptic regularity on `H^s`,
  `WF_(s + r)(S) ⊆ WF_s(R) ∪ Char(D)`.
* `Distribution.IsMicrolocallySobolevAt.of_forall_mem_differentialOperators` and
  `sobolevWaveFrontSet_subset_iUnion_sobolevWaveFrontSet_union_of_forall_mem_differentialOperators`
  in the namespace `Distribution`: microlocal elliptic regularity on `H^s` for square systems,
  `WF_(s + m)(S i) ⊆ (⋃ j, WF_s(R j)) ∪ Char(D)`.
* `Distribution.IsLocallySobolevAt.of_forall_mem_differentialOperators`,
  `Distribution.IsLocallyMemSobolevAt.of_forall_mem_differentialOperators`,
  `Distribution.IsLocallyMemBesovAt.of_forall_mem_differentialOperators`,
  `Distribution.IsLocallyCkHolderAt.of_forall_mem_differentialOperators`: interior elliptic
  regularity on `H^s`, `H^{s,p}`, and `B^s_{p,q}`, and the local Schauder theorem on `C^{j,α}`, for
  square systems of such transposes.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) and (4.6)–(4.11), and Lecture II, (3.1)–(3.8).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 8.3.1, and
  *III*, §18.1.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace TestFunction
open scoped BesselPotentialSpace ContDiff Distributions ENNReal LineDeriv Manifold NNReal
  SchwartzMap Topology

namespace Distribution

open TauCeti Metric

/-! ### Besov mapping property of transposes -/

section Transpose

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

end Transpose

/-! ### Scalar differential operators and microlocal regularity for systems -/

section DifferentialOperators

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)}
  {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {r : ℕ} {S R : 𝓓'(Ω, ℂ)}

end DifferentialOperators

/-! ### Square systems of differential operators in Grothendieck's sense -/

section DifferentialSystems

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {τ : ι × ι → Type*} {t : ∀ p, Finset (τ p)} {k : ∀ p, τ p → ℕ}
  {v : ∀ p a, Fin (k p a) → CoordinateSpace n} {g : ∀ p, τ p → CoordinateSpace n → ℝ}

omit [DecidableEq ι] in
/-- The `j`-th frame component of the system `∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*` applied
to `T` is `∑ i, ∑ a ∈ t (i, j), g a ∂^(v a) (bᵢ* ∘ T)`. -/
private theorem mapCLM_coord_sum_sigma (b : Module.Basis ι ℂ V) (T : 𝓓'(Ω, V)) (j : ι) :
    mapCLM ((b.coord j).toContinuousLinearMap.restrictScalars ℝ)
      (∑ a ∈ Finset.univ.sigma t, mapCLM
        (((b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2)).restrictScalars ℝ)
        (smulLeftCLM Ω V ⊤ (g a.1 a.2) (∂^{v a.1 a.2} T))) =
      ∑ i, ∑ a ∈ t (i, j), (1 : ℂ) • smulLeftCLM Ω ℂ ⊤ (g (i, j) a)
        (∂^{v (i, j) a} (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T)) := by
  classical
  ext φ
  simp [Finset.sum_sigma, Fintype.sum_prod_type, iteratedLineDerivOp_apply_apply,
    Finsupp.single_apply]

omit [DecidableEq ι] in
/-- The frame components of the differential symbol of order `m` of the system
`∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*` are `i ^ m` times the principal symbols of its scalar
entries. -/
private theorem coord_differentialSymbol_sigma_apply (b : Module.Basis ι ℂ V) (m : ℕ)
    (x ξ : CoordinateSpace n) (w : V) (j : ι) :
    b.coord j (differentialSymbol {a ∈ Finset.univ.sigma t | k a.1 a.2 = m} (fun a ↦ v a.1 a.2)
      (fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
        (x, ξ) w) =
      Complex.I ^ m * ∑ i, principalSymbol (t (i, j)) (fun a y ↦ 1 * (g (i, j) a y : ℂ))
        (v (i, j)) m x ξ * b.coord i w := by
  classical
  rw [differentialSymbol_eq_sum_pow_mul]
  simp only [Finset.sum_filter, Finset.sum_sigma, Fintype.sum_prod_type, sum_apply, map_sum,
    Module.Basis.coord_apply, one_mul, principalSymbol_def, constCoeffPrincipalSymbol_def,
    Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum, mul_ite, mul_zero]
  -- Only the summands with `bⱼ` in the image contribute to the `j`-th component.
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single j fun j' hj' ↦ Finset.sum_eq_zero fun a _ ↦ by
    split_ifs <;> simp [← Complex.coe_smul, hj']]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h
  · simp [h, ← Complex.coe_smul, real_inner_comm]
    ring
  · simp

/-- If the matrix of the principal symbols of the scalar entries is invertible at `(x, ξ)`, then so
is the differential symbol of the top-order part of the system
`∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*`. -/
private theorem isInvertible_differentialSymbol_sigma (b : Module.Basis ι ℂ V) {m : ℕ}
    {x ξ : CoordinateSpace n}
    (h : (Matrix.of fun i j ↦ principalSymbol (t (i, j)) (fun a y ↦ 1 * (g (i, j) a y : ℂ))
      (v (i, j)) m x ξ).det ≠ 0) :
    (differentialSymbol {a ∈ Finset.univ.sigma t | k a.1 a.2 = m} (fun a ↦ v a.1 a.2)
      (fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
        (x, ξ)).IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2
    ((injective_iff_map_eq_zero _).2 fun w hw ↦ ?_)
  -- The frame coordinates of `w` are killed by the matrix of principal symbols.
  have hc : Matrix.vecMul (fun i ↦ b.coord i w) (Matrix.of fun i j ↦ principalSymbol (t (i, j))
      (fun a y ↦ 1 * (g (i, j) a y : ℂ)) (v (i, j)) m x ξ) = 0 := by
    funext j
    have hj := congrArg (b.coord j) hw
    rw [coord_differentialSymbol_sigma_apply, map_zero] at hj
    simpa [Matrix.vecMul, dotProduct, mul_comm, Complex.I_ne_zero] using hj
  exact b.ext_elem fun i ↦ by simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero h hc) i

variable {D : ι → ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯} {r : ℕ} {x : CoordinateSpace n}

/-- **Ellipticity of a system in coordinates is an open condition.** Let the scalar entries
`∑ a ∈ t (i, j), g a ∂^(v a)` of orders at most `r` have the principal symbols `(-1) ^ r` times
those of differential operators `D i j` on `C^∞(ℝⁿ)` whose matrix of principal symbols is invertible
at `x` at every `ξ ≠ 0`. Then the top-order differential symbol of the system
`∑ i j, bⱼ (∑ a ∈ t (i, j), g a ∂^(v a)) bᵢ*` is invertible at every point of an open neighbourhood
of `x` and every `ξ ≠ 0`. -/
private theorem exists_isOpen_forall_isInvertible_differentialSymbol_sigma
    (b : Module.Basis ι ℂ V) (hg : ∀ p a, ContDiff ℝ ∞ (g p a)) (hk : ∀ p, ∀ a ∈ t p, k p a ≤ r)
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (hσD : ∀ p ξ, principalSymbol (t p) (fun a y ↦ 1 * (g p a y : ℂ)) (v p) r x ξ =
      (((-1) ^ r * TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
        BoundarylessManifold.isInteriorPoint ⟨D p.1 p.2, hD p.1 p.2⟩
        (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) : ℝ) : ℂ))
    (hσ : ∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, ∀ ξ, ξ ≠ 0 →
      (differentialSymbol {a ∈ Finset.univ.sigma t | k a.1 a.2 = r} (fun a ↦ v a.1 a.2)
        (fun a y ↦ g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
          (y, ξ)).IsInvertible := by
  classical
  have hb : ∀ a ∈ Finset.univ.sigma t, ContDiff ℝ ∞ fun y ↦
      g a.1 a.2 y • (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2) :=
    fun a _ ↦ (hg a.1 a.2).smul contDiff_const
  have hk' : ∀ a ∈ Finset.univ.sigma t, k a.1 a.2 ≤ r := fun a ha ↦
    hk a.1 a.2 (Finset.mem_sigma.1 ha).2
  -- The system is elliptic at `x`: its principal symbol matrix is `(-1) ^ r σ(D)`.
  have hx (ξ : CoordinateSpace n) (hξ : ξ ≠ 0) :=
    isInvertible_differentialSymbol_sigma (t := t) (k := k) (v := v) (g := g) b (m := r) (x := x)
      (ξ := ξ)
      (Matrix.det_ne_zero_of_forall_eq_mul_ofReal (c := (-1) ^ r) (pow_ne_zero _ (by norm_num))
        (fun i j ↦ by simpa using hσD (i, j) ξ) (hσ ξ hξ))
  -- Invertibility of the principal symbol is an open condition in the position.
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1
    (HomogeneousSymbol.eventually_forall_isInvertible_coefficient
      (ClassicalSymbol.ofDifferentialSymbol r _ _ _ hb hk').principal (x := x) fun ξ hξ ↦ by
        rw [ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ]
        exact hx ξ hξ)
  exact ⟨O, hOo, hxO, fun y hy ξ hξ ↦ by
    rw [← ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ hb hk' hξ]
    exact hO y hy ξ hξ⟩

omit [DecidableEq ι] in
/-- **Locality of a square system of transposes.** Let `R j : φ ↦ ∑ i, S i (D i j φ)` on `Ω`, and
let `R' (i, j) : φ ↦ u i (D i j φ)` on `ℝⁿ` for distributions `u i` that agree with `S i` on an open
set `B ≤ Ω`. Then `∑ i, R' (i, j)` agrees with `R j` on `B`. -/
private theorem restrictCLM_sum_eq_restrictCLM_of_forall_mem_differentialOperators
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {B : Opens (CoordinateSpace n)} (hBΩ : B ≤ Ω)
    {u : ι → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hu : ∀ i, (restrictCLM (u i) : 𝓓'(B, ℂ)) = restrictCLM (S i))
    {R' : ι × ι → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hR' : ∀ p (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      ⇑ψ = D p.1 p.2 f → R' p φ = u p.1 ψ) (j : ι) :
    (restrictCLM (∑ i, R' (i, j)) : 𝓓'(B, ℂ)) = restrictCLM (R j) := by
  ext φ
  let f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
    ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩
  -- The test functions `D i j φ` on `B`.
  choose ψ hψ using fun i ↦ TestFunction.exists_coe_eq_of_tsupport_subset
    (φ := φ) (contMDiff_iff_contDiff.1 (D i j f).contMDiff).contDiffOn
    (TauCeti.tsupport_differentialOperators_apply_subset (hD i j) f)
  rw [restrictCLM_apply, restrictCLM_apply, sum_apply,
    hR j _ (fun i ↦ TestFunction.monoCLM ℝ (ψ i)) f (by simp [f, hBΩ]) fun i ↦ by
      simp [hBΩ, hψ]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hR' (i, j) _ (TestFunction.monoCLM ℝ (ψ i)) f (by simp [f]) (by simp [hψ]),
    ← restrictCLM_apply, hu i, restrictCLM_apply]

/-- **Interior elliptic regularity on `H^s` for square systems of differential operators.** Let
`D i j`, for `i j` in a finite type `ι`, be differential operators of order at most `r` on
`C^∞(ℝⁿ)`, in Grothendieck's sense, whose matrix of principal symbols `σ(D i j)(x, ⟪ξ, ·⟫)` is
invertible at every `ξ ≠ 0`. If `R j` is the transpose `φ ↦ ∑ i, S i (D i j φ)` of distributions
`S i` on `Ω`, and every `R j` is `H^s` near `x`, then every `S i` is `H^(s + r)` near `x`. In local
frames, a differential operator between vector bundles is such a system. -/
theorem IsLocallySobolevAt.of_forall_mem_differentialOperators
    (hD : ∀ i j, D i j ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    {S R : ι → 𝓓'(Ω, ℂ)}
    (hR : ∀ j (φ : 𝓓(Ω, ℝ)) (ψ : ι → 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ →
      (∀ i, ⇑(ψ i) = D i j f) → R j φ = ∑ i, S i (ψ i))
    {s : ℝ} (hσ : ∀ ξ, ξ ≠ 0 → (Matrix.of fun i j ↦ TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0)
    (h : ∀ j, (R j).IsLocallySobolevAt s x) (i : ι) : (S i).IsLocallySobolevAt (s + r) x := by
  have hx : x ∈ Ω := (h i).mem
  have hx' : x ∈ (⊤ : Opens (CoordinateSpace n)) := trivial
  obtain ⟨χ, B, hBΩ, hxB, hχB⟩ := TestFunction.exists_opens_le_forall_eq_one (n := ⊤) hx
  -- The cut-off components `u i = χ S i`, distributions on `ℝⁿ` which agree with `S i` on `B`.
  set u : ι → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) := fun i ↦
    TemperedDistribution.toDistribution ⊤
      ((S i).cutoffTempered (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ))
  have hu (i : ι) : (restrictCLM (u i) : 𝓓'(B, ℂ)) = restrictCLM (S i) :=
    restrictCLM_toDistribution_cutoffTempered (S i) hBΩ le_top fun y hy ↦ by simp [hχB y hy]
  -- The transposes `R' (i, j)` of the `u i` by the `D i j`, and their coordinate expressions.
  choose τ t k v g hg hk hσD hT using fun p : ι × ι ↦
    exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators (hD p.1 p.2)
  choose R' hR' _ using fun p : ι × ι ↦
    exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators (hD p.1 p.2)
      (u p.1)
  -- The distribution `U` with frame components `u i`, and the system `P` acting on it, whose
  -- `j`-th frame component is `∑ i, R' (i, j)`; it agrees with `R j` on `B`.
  set b := (EuclideanSpace.basisFun ι ℂ).toBasis
  set U : 𝓓'((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ ι) :=
    ∑ i, mapCLM ((ContinuousLinearMap.toSpanSingleton ℂ (b i)).restrictScalars ℝ) (u i)
  have hUu (i : ι) : mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) U = u i :=
    mapCLM_coord_sum_mapCLM_toSpanSingleton b u i
  have hPU (j : ι) := mapCLM_coord_sum_sigma (t := t) (v := v) (g := g) b U j
  simp only [hUu, ← hT _ ⊤ _ _ (hR' _)] at hPU
  have hloc := restrictCLM_sum_eq_restrictCLM_of_forall_mem_differentialOperators hD hR hBΩ hu hR'
  -- So `P U` is `H^s` near `x`, and `P` is elliptic near `x`.
  have hPx : x ∉ (∑ a ∈ Finset.univ.sigma t, mapCLM
      (((b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2)).restrictScalars ℝ)
      (Distribution.smulLeftCLM ⊤ _ ⊤ (g a.1 a.2) (∂^{v a.1 a.2} U))).vectorSobolevSingularSupport
        s :=
    (notMem_vectorSobolevSingularSupport_iff_forall_basis b hx').2 fun j ↦ by
      rw [hPU j, ← isLocallySobolevAt_restrictCLM_iff le_top hxB, hloc j,
        isLocallySobolevAt_restrictCLM_iff hBΩ hxB]
      exact h j
  obtain ⟨O, hO, hxO, hell⟩ :=
    exists_isOpen_forall_isInvertible_differentialSymbol_sigma b hg hk hD (hσD · x) hσ
  -- Elliptic regularity for the system on `ℝⁿ` gives `U`, hence `u i`, in `H^(s + r)` near `x`.
  have hU : x ∉ U.vectorSobolevSingularSupport (s + r) := fun hxU ↦ hPx <|
    vectorSobolevSingularSupport_inter_subset_sum_mapCLM_smulLeftCLM_iteratedLineDerivOp
      (t := Finset.univ.sigma t) (k := fun a ↦ k a.1 a.2) (m := fun a ↦ v a.1 a.2)
      (A := fun a ↦ (b.coord a.1.1).toContinuousLinearMap.smulRight (b a.1.2))
      (fun a ↦ hg a.1 a.2) (fun a ha ↦ hk a.1 a.2 (Finset.mem_sigma.1 ha).2) hO hell s U
      ⟨hxU, hxO⟩
  have hUi := (notMem_vectorSobolevSingularSupport_iff_forall_basis b hx').1 hU i
  rwa [hUu, ← isLocallySobolevAt_restrictCLM_iff le_top hxB, hu i,
    isLocallySobolevAt_restrictCLM_iff hBΩ hxB] at hUi

end DifferentialSystems

end Distribution
