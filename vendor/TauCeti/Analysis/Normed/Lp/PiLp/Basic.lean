/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Lp/PiLp/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Comparisons of finite product norms and distances

The finite `Lᵖ` norm is nonnegative for every exponent and respects coordinatewise bounds on
norms, including when the two families have different target spaces. This compares scalar
evaluations of a vector family with the vector family's `Lᵖ` norm. Weighted Hölder gives the
cardinality factor for decreasing the exponent (`PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm`).
For a nonempty index type with scalar fibres, the constant vector attains this factor for the
coordinate identity (`ContinuousLinearMap.norm_id_piLp`).
For constant fibres we deduce the bound for the image of a family under a map of bounded growth,
the norm of a family
of multiples of one vector (for `p ≠ 0`), and the invariance of the norm under reindexing. For
`p ≥ 1`, a linear combination `∑ i, s i • v i` with the coordinates of `s` as coefficients has
norm at most `‖s‖ * ∑ i, ‖v i‖`. For constant fibres and `p = 2`, a difference `v i - v j` of two
coordinates has norm at most `√2 * ‖v‖` (`PiLp.norm_sub_le_sqrt_two_mul_norm`), so
`v ↦ v i - v j` is `√2`-Lipschitz (`PiLp.lipschitzWith_apply_sub_apply`). A vector with a
coordinate of positive norm has positive `Lᵖ` norm for every `p`
(`PiLp.norm_pos_of_norm_apply_pos`), and for
`0 < q < ∞` and `p ≠ 0`, rescaling a nonnegative family `c` to
`(‖c‖_q (c i / ‖c‖_q) ^ (q / p))_i` moves it from `ℓ^q` to `ℓ^p` without changing its norm
(`PiLp.norm_toLp_mul_div_rpow`).

For `p ≥ 1`, the `Lᵖ` distance dominates the sup distance, and the `Lᵖ` norm the sup norm
(`PiLp.norm_ofLp_le`). In the other direction, the `L²`
distance is at most the square root of the number of coordinates times the sup distance.
These estimates give inclusions between balls in the two metrics. The corresponding
Cauchy–Schwarz estimate bounds the sum of coordinate norms by `√(card ι)` times the `L²` norm;
conversely, for `p ≥ 1` the `Lᵖ` norm is at most the sum of coordinate norms
(`PiLp.norm_le_sum_norm`), which is in turn at most `card ι` times the `Lᵖ` norm
(`PiLp.sum_norm_le_card_mul_norm`). Together, a bound between sums of coordinate norms gives a
bound between an `Lᵖ` norm and an `L²` norm (`PiLp.exists_norm_le_mul_norm_of_sum_norm_le`).
The coordinate spaces may be different seminormed groups, or pseudometric spaces for the
distance comparisons. A squared-norm bound of `(k + 1) * t²` for a vector of `L²`
also bounds the number of coordinates with norm exceeding a nonnegative `t` by `k`
(`PiLp.card_filter_lt_norm_le`). For `0 < p < ∞`, bounds `‖x i‖ ^ p F ≤ G i` on the coordinate
shares of `‖x‖ ^ p F` add up to `‖x‖ ^ p F ≤ ∑ i, G i` (`PiLp.norm_rpow_mul_le_sum`).

Extending a vector of `Lᵖ(ι, E)` by zero along an embedding `f : ι ↪ ι'` places its coordinate `i`
in the slot `f i`, and the vectors so obtained are those whose coordinates outside the range of
`f` vanish. In particular, extending a vector of `Lᵖ(Fin k, E)` by zero onto the first `k`
coordinates of `Lᵖ(Fin n, E)`, for `k ≤ n`, places its coordinates in the slots `j < k`; the
vectors so obtained are those whose coordinates `j ≥ k` vanish.
The finite sum against a zero-extended vector reduces to the sum over its original coordinates.
Over an index type with at most one element and for `p ≠ 0`, the `Lᵖ` norm is the norm of the
coordinate.
Reindexing the coordinates along the identity bijection is the identity.
Maps into `PiLp p β` converge uniformly exactly when each coordinate does. A product
`PiLp p E` of nonempty uniform spaces is complete if and only if every factor `E i` is
(`PiLp.completeSpace_iff`).

We also record `PiLp.univ_sum_single` (and its one-coordinate case `PiLp.unique_single`), the norm
congruence `PiLp.norm_eq_of_forall_norm_eq` (and
`PiLp.norm_toLp_comp_separationQuotient`), the scaled comparison
`PiLp.norm_le_mul_of_forall_norm_le_mul`, the coordinatewise mask `PiLp.coordIndicator`, the
coordinate isometry `PiLp.singleLI` (and the continuous coordinate inclusion `PiLp.singleCLM`),
the power identity `PiLp.norm_rpow_eq_sum`, coordinatewise decomposition
`ContinuousLinearMap.sum_comp_piLpSingleCLM`, and coordinatewise submodule restriction
`LinearIsometryEquiv.submodulePiLp`.

For a family of operators `T i : E i →L[𝕜] F i`, the block-diagonal operator
`PiLp.piMap p T : PiLp p E →L[𝕜] PiLp p F` acts coordinatewise; it is
`ContinuousLinearMap.piMap T` transported along `PiLp.continuousLinearEquiv`. For `p = 2` and
Hilbert spaces this is the orthogonal direct sum of the `T i` on a finite Hilbert sum. Its
coordinates and its action on coordinate inclusions are computed blockwise
(`PiLp.proj_comp_piMap`, `PiLp.piMap_comp_singleCLM`), and for `p ≥ 1` its operator norm is at
most any common bound on the norms of the blocks (`PiLp.norm_piMap_le`).

## Source

The coordinate-norm estimate is adapted from
`ForTauCeti/Analysis/Matrix/EntrywiseOpNorm.lean` in the
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization).
Original copyright (c) 2026 Kitware, Inc.; Apache-2.0.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {E F : ι → Type*}

/-- Every finite `PiLp` vector is the sum of its coordinate `PiLp.single` vectors; compare
`Finset.univ_sum_single`. -/
theorem univ_sum_single [DecidableEq ι] [∀ i, AddCommGroup (E i)] (x : PiLp p E) :
    ∑ i, single p i (x i) = x :=
  WithLp.ofLp_injective p <| by simp [WithLp.ofLp_sum, Finset.univ_sum_single]

end PiLp

namespace ContinuousLinearMap

end ContinuousLinearMap

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {E F : ι → Type*}

variable [∀ i, SeminormedAddCommGroup (E i)]

section SingleLI

variable (p E) [Fact (1 ≤ p)] [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [∀ i, Module 𝕜 (E i)]

variable {p E}

end SingleLI

/-- For `p ≥ 1`, the `Lᵖ` norm of a vector is at most the sum of the norms of its coordinates, by
the triangle inequality for its decomposition into coordinate vectors. -/
theorem norm_le_sum_norm [Fact (1 ≤ p)] (x : PiLp p E) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  calc ‖x‖ = ‖∑ i, single p i (x i)‖ := by rw [univ_sum_single]
    _ ≤ ∑ i, ‖single p i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ := by simp only [norm_single]

/-- The sum of coordinate norms of a vector is at most `√(card ι)` times its `L²` norm. -/
theorem sum_norm_le_sqrt_card_mul_norm (x : PiLp 2 E) :
    ∑ i, ‖x i‖ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  simpa [PiLp.norm_eq_of_L2] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ 1) (fun i ↦ ‖x i‖)

/-- **Comparing norms through sums of coordinate norms.** If the coordinate norms of `f x` add up
to at most `C` times those of `g x`, for every `x`, then for `p ≥ 1` the `Lᵖ` norm of `f x` is at
most a constant times the `L²` norm of `g x`, uniformly in `x`: compare both norms with the sums
of coordinate norms (`PiLp.norm_le_sum_norm`, `PiLp.sum_norm_le_sqrt_card_mul_norm`). -/
theorem exists_norm_le_mul_norm_of_sum_norm_le [Fact (1 ≤ p)] {X κ : Type*} [Fintype κ]
    {β : κ → Type*} [∀ j, SeminormedAddCommGroup (β j)] {f : X → PiLp p β} {g : X → PiLp 2 E}
    {C : ℝ} (h : ∀ x, ∑ j, ‖f x j‖ ≤ C * ∑ i, ‖g x i‖) :
    ∃ C', ∀ x, ‖f x‖ ≤ C' * ‖g x‖ := by
  refine ⟨|C| * Real.sqrt (Fintype.card ι), fun x ↦ ?_⟩
  calc ‖f x‖ ≤ ∑ j, ‖f x j‖ := norm_le_sum_norm _
    _ ≤ |C| * ∑ i, ‖g x i‖ := (h x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    _ ≤ |C| * (Real.sqrt (Fintype.card ι) * ‖g x‖) :=
      mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_card_mul_norm _) (abs_nonneg C)
    _ = |C| * Real.sqrt (Fintype.card ι) * ‖g x‖ := (mul_assoc ..).symm

section Constant

variable [Fact (1 ≤ p)] {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A linear combination `∑ i, s i • v i` whose coefficients are the coordinates of a vector `s`
of `Lᵖ`, `p ≥ 1`, has norm at most `‖s‖ * ∑ i, ‖v i‖`. -/
theorem norm_sum_smul_le {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] (s : PiLp p fun _ : ι ↦ 𝕜) (v : ι → F) :
    ‖∑ i, s i • v i‖ ≤ ‖s‖ * ∑ i, ‖v i‖ := by
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (norm_smul_le _ _).trans <| mul_le_mul_of_nonneg_right (norm_apply_le s i) (norm_nonneg _)

end Constant

section L2

variable {E : Type*} [SeminormedAddCommGroup E]

end L2

section PseudoMetricSpace

variable [Fact (1 ≤ p)] {β : ι → Type*} [∀ i, PseudoMetricSpace (β i)]

end PseudoMetricSpace

section SeminormedAddCommGroup

variable {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]

end SeminormedAddCommGroup

section UniformSpace

variable {β : ι → Type*} [∀ i, UniformSpace (β i)]

end UniformSpace

section Single

variable [DecidableEq ι]

end Single

section coordIndicator

variable {ι' α : Type*}

end coordIndicator

end PiLp

namespace ContinuousLinearMap

end ContinuousLinearMap

namespace LinearIsometry

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] {ι ι' : Type*} [Fintype ι] [Fintype ι'] {k n : ℕ}

/-- Extending a vector of `Lᵖ(ι, E)` by zero along an embedding `f : ι ↪ ι'` puts its coordinate
`i` in the slot `f i`. -/
theorem piLpExtendByZero_apply_apply (f : ι ↪ ι') (v : PiLp p fun _ : ι ↦ E) (i : ι) :
    piLpExtendByZero p 𝕜 E f v (f i) = v i := by
  simpa using f.injective.extend_apply (fun i ↦ v i) 0 i

/-- The vectors of `Lᵖ(ι', E)` obtained by extending a vector of `Lᵖ(ι, E)` by zero along an
embedding `f : ι ↪ ι'` are those whose coordinates outside the range of `f` vanish. -/
theorem range_piLpExtendByZero (f : ι ↪ ι') :
    Set.range (piLpExtendByZero p 𝕜 E f) =
      {y : PiLp p fun _ : ι' ↦ E | ∀ j ∉ Set.range f, y j = 0} := by
  refine Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨w, rfl⟩ j hj
    exact piLpExtendByZero_apply_eq_zero hj w
  · refine ⟨WithLp.toLp p fun i ↦ y (f i), PiLp.ext fun j ↦ ?_⟩
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [piLpExtendByZero_apply_apply, PiLp.toLp_apply]
    · rw [piLpExtendByZero_apply_eq_zero hj, hy j hj]

/-- Extending a vector of `Lᵖ(Fin k, E)` by zero onto the first `k` coordinates of
`Lᵖ(Fin n, E)` puts its coordinates in the slots `j < k` and zeros elsewhere. -/
theorem piLpExtendByZero_castLEEmb_apply (hk : k ≤ n) (w : PiLp p fun _ : Fin k ↦ E)
    (j : Fin n) :
    piLpExtendByZero p 𝕜 E (Fin.castLEEmb hk) w j = if h : j.val < k then w ⟨j, h⟩ else 0 := by
  split_ifs with h
  · simpa only [Fin.castLEEmb_apply, Fin.castLE_mk, Fin.eta] using
      piLpExtendByZero_apply_apply (Fin.castLEEmb hk) w ⟨j, h⟩
  · exact piLpExtendByZero_apply_eq_zero (by simpa [Fin.range_castLE] using h) w

/-- The vectors of `Lᵖ(Fin n, E)` obtained by extending a vector of `Lᵖ(Fin k, E)` by zero are
those whose coordinates `j ≥ k` vanish. -/
theorem range_piLpExtendByZero_castLEEmb (hk : k ≤ n) :
    Set.range (piLpExtendByZero p 𝕜 E (Fin.castLEEmb hk)) =
      {y : PiLp p fun _ : Fin n ↦ E | ∀ j : Fin n, k ≤ j.val → y j = 0} := by
  simp [range_piLpExtendByZero, Fin.range_castLE]

end LinearIsometry

namespace LinearIsometry

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 : Type*} [SeminormedRing 𝕜]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']

end LinearIsometry

namespace PiLp

variable {𝕜 ι : Type*} {E F G : ι → Type*} (p : ℝ≥0∞) [Semiring 𝕜]
variable [∀ i, AddCommGroup (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, Module 𝕜 (E i)]
variable [∀ i, AddCommGroup (F i)] [∀ i, TopologicalSpace (F i)] [∀ i, Module 𝕜 (F i)]
variable [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module 𝕜 (G i)]

/-- The block-diagonal operator `x ↦ (T i (x i))ᵢ` between the `Lᵖ` products of two families of
topological modules. For `p = 2` and Hilbert spaces this is the orthogonal direct sum of the
operators `T i` on finite Hilbert sums. -/
noncomputable def piMap (T : ∀ i, E i →L[𝕜] F i) : PiLp p E →L[𝕜] PiLp p F :=
  (PiLp.continuousLinearEquiv p 𝕜 E).symm.arrowCongrEquiv (PiLp.continuousLinearEquiv p 𝕜 F).symm
    (ContinuousLinearMap.piMap T)

@[simp]
theorem piMap_apply (T : ∀ i, E i →L[𝕜] F i) (x : PiLp p E) (i : ι) :
    piMap p T x i = T i (x i) :=
  (rfl)

/-- A block-diagonal operator with injective blocks is injective. -/
theorem piMap_injective {T : ∀ i, E i →L[𝕜] F i} (hT : ∀ i, Function.Injective (T i)) :
    Function.Injective (piMap p T) := fun _ _ h ↦
  WithLp.ofLp_injective p (Function.Injective.piMap hT (congrArg WithLp.ofLp h))

end PiLp

namespace PiLp

variable {𝕜 ι : Type*} {E F : ι → Type*} (p : ℝ≥0∞) [Semiring 𝕜]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]

end PiLp

namespace PiLp

variable {𝕜 ι : Type*} [Fintype ι] {E F : ι → Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]

end PiLp

namespace LinearIsometryEquiv

section CongrLeft

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] {ι : Type*} [Fintype ι]

end CongrLeft

section SubmodulePiLp
variable {ι 𝕜 X : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Ring 𝕜]
  [SeminormedAddCommGroup X] [Module 𝕜 X] {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)]
  [∀ i, Module 𝕜 (F i)] (e : X ≃ₗᵢ[𝕜] PiLp p F) (M : Submodule 𝕜 X)
  (N : ∀ i, Submodule 𝕜 (F i)) (hMN : ∀ x, x ∈ M ↔ ∀ i, e x i ∈ N i)

end SubmodulePiLp

end LinearIsometryEquiv

namespace PiLp

variable {ι : Type*} {E : ι → Type*} (p : ℝ≥0∞) [∀ i, UniformSpace (E i)] [∀ i, Nonempty (E i)]

end PiLp
