/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialOperator/Transpose/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow
public import TauCeti.Geometry.Manifold.ContMDiffMap.Integrable
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# The formal transpose of a differential operator

Let `μ` be a measure on a manifold `M`. A linear operator `D'` on the algebra `C^∞(M)` of smooth
real functions is a *formal transpose* of `D` with respect to `μ` (`LinearMap.IsFormalTranspose`)
when

`∫ (D f) g dμ = ∫ f (D' g) dμ`

for all smooth `f` and `g` one of which has compact support. This is the operator through which
`D` acts on distributions, `⟨D T, φ⟩ = ⟨T, D' φ⟩`, and it depends on the density `μ`: with respect
to a weighted measure it differs from the transpose for the unweighted one. For real functions the
transpose is also the formal adjoint for the `L²(μ)` inner product.

Since continuous functions are determined by their integrals against compactly supported smooth
functions, the formal transpose is unique whenever `μ` is locally finite and positive on open sets
of a Hausdorff σ-compact manifold (`LinearMap.IsFormalTranspose.unique`), and
`LinearMap.formalTranspose` picks it.

Differential operators are taken in Grothendieck's sense (`TauCeti.differentialOperators`):
operators all of whose `(m + 1)`-fold commutators with multiplication operators vanish. They are
local and do not enlarge supports, which makes formal transposes of differential operators reverse
compositions. Multiplication operators are their own transposes, so
the transpose of a commutator `[D, a]` is `-[D', a]`; hence the `m`-fold commutators of a transpose
`D'` are `(-1) ^ m` times those of `D`, and a formal transpose of a differential operator of order
at most `m` that is a differential operator has order at most `m`, and on a boundaryless manifold
its principal symbol is `ξ ↦ (-1) ^ m σ(ξ)`.

On a finite-dimensional real vector space `E` with an additive Haar measure, every differential
operator `D` of order at most `m` has a formal transpose of order at most `m`, the same for every
Haar measure. In coordinates, with `D f = ∑_{|α| ≤ m} c_α ∂^α f`, it is the operator

`Dᵗ g = ∑_{|α| ≤ m} (-1) ^ |α| ∂^α (c_α g)`

(`LinearMap.isFormalTranspose_coordinateOperator`): integration by parts moves each directional
derivative `∂_v` to the other factor as `-∂_v` (`LinearMap.isFormalTranspose_lineDerivation`).
On differential operators, `LinearMap.formalTranspose` is therefore linear, involutive and reverses
compositions.

## Main definitions

* `LinearMap.IsFormalTranspose D D' μ`: `D'` is a formal transpose of `D` with respect to `μ`.
* `LinearMap.formalTranspose D μ`: the formal transpose of `D`, if it has one, and `0` otherwise.

## Main results

* `LinearMap.IsFormalTranspose.unique`: uniqueness of formal transposes.
* `LinearMap.isFormalTranspose_self_of_mem_differentialOperators_zero`: operators of order zero,
  that is multiplication operators, are their own transposes.
* `LinearMap.IsFormalTranspose.smulCommutator`: the transpose of `[D, a]` is `-[D', a]`.
* `LinearMap.IsFormalTranspose.withDensity`: if `D'` is a transpose of `D` with respect to `μ`,
  `ρ ≥ 0` is smooth and `ρ D'' g = D' (ρ g)` for all `g`, then `D''` is a transpose of `D` with
  respect to the weighted measure `ρ μ` (for `ρ > 0`, `D'' g = ρ⁻¹ D' (ρ g)`).
* `LinearMap.IsFormalTranspose.mem_differentialOperators`: a formal transpose of a differential
  operator of order at most `m` that is a differential operator has order at most `m`.
* `LinearMap.IsFormalTranspose.smoothPrincipalSymbol_eq`: on a boundaryless manifold, its principal
  symbol is `(-1) ^ m` times that of the operator.
* `LinearMap.IsFormalTranspose.mem_differentialOperators_of_neg_one_pow_smul`,
  `LinearMap.IsFormalTranspose.mem_differentialOperators_two_mul_of_self`: if `(-1) ^ m D` is a
  formal transpose of an operator `D` of order at most `m + 1`, then `D` has order at most `m`; in
  particular a formally self-adjoint operator of order at most `2 k + 1` has order at most `2 k`.
* `LinearMap.isFormalTranspose_lineDerivation`: the formal transpose of `∂_v` is `-∂_v`.
* `LinearMap.isFormalTranspose_multiIndexDeriv`,
  `LinearMap.isFormalTranspose_coordinateOperator`, `LinearMap.formalTranspose_multiIndexDeriv`,
  `LinearMap.formalTranspose_coordinateOperator`: the formal transposes of `∂^α` and of a
  coordinate expression.
* `LinearMap.isFormalTranspose_formalTranspose`,
  `LinearMap.formalTranspose_mem_differentialOperators`: a differential operator of order at most
  `m` has a formal transpose with respect to an additive Haar measure, again of order at most `m`;
  by `LinearMap.formalTranspose_eq_of_isAddHaarMeasure` it does not depend on the Haar measure.
* `LinearMap.formalTranspose_eq_iff`,
  `LinearMap.integral_apply_mul_eq_integral_mul_formalTranspose_apply`: on differential operators,
  `LinearMap.formalTranspose` is characterized by integration by parts.
* `LinearMap.formalTranspose_formalTranspose`, `LinearMap.formalTranspose_comp`,
  `LinearMap.formalTranspose_pow`, `LinearMap.formalTranspose_add`,
  `LinearMap.formalTranspose_smul`, `LinearMap.formalTranspose_sum`: the formal transpose is a
  linear involution of the differential operators that reverses compositions.
* `LinearMap.formalTranspose_mulLeft_comp_lineDerivation`: the formal transpose of `c ∂_v` is
  `-c ∂_v - (∂_v c)`, not just `-c ∂_v`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §§3.1 and 6.1 (formal transposes of differential operators).
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
-/

public section

noncomputable section

open MeasureTheory Finset Function TauCeti
open scoped ContDiff Manifold

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]

/-- A linear operator `D'` on `C^∞(M)` is a *formal transpose* of `D` with respect to the measure
`μ` if `∫ (D f) g dμ = ∫ f (D' g) dμ` for all smooth functions `f` and `g` one of which has compact
support. -/
def IsFormalTranspose (D D' : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) (μ : Measure M) :
    Prop :=
  ∀ f g : C^∞⟮I, M; ℝ⟯, HasCompactSupport f ∨ HasCompactSupport g →
    ∫ x, D f x * g x ∂μ = ∫ x, f x * D' g x ∂μ

variable {D D' D₁ D₂ D₁' D₂' : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯} {μ : Measure M}

/-! ### The algebra of formal transposes -/

/-- Formal transposition is symmetric: if `D'` is a formal transpose of `D`, then `D` is one of
`D'`. -/
theorem IsFormalTranspose.symm (h : D.IsFormalTranspose D' μ) : D'.IsFormalTranspose D μ := by
  intro f g hfg
  calc ∫ x, D' f x * g x ∂μ = ∫ x, D g x * f x ∂μ := by
        simp_rw [mul_comm _ (g _)]; exact (h g f hfg.symm).symm
    _ = ∫ x, f x * D g x ∂μ := by simp_rw [mul_comm (D g _)]

/-- The identity is its own formal transpose, for every measure. -/
protected theorem IsFormalTranspose.one :
    (1 : Module.End ℝ C^∞⟮I, M; ℝ⟯).IsFormalTranspose 1 μ :=
  fun _ _ _ ↦ rfl

/-- Formal transposes are compatible with negation. -/
theorem IsFormalTranspose.neg (h : D.IsFormalTranspose D' μ) :
    (-D).IsFormalTranspose (-D') μ := by
  intro f g hfg
  simp only [LinearMap.neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, neg_mul, mul_neg,
    integral_neg, h f g hfg]

/-- The formal transpose of a composition is the composition of the formal transposes in the
reverse order, provided the inner operator and the transpose of the outer one do not enlarge
supports. -/
theorem IsFormalTranspose.comp (h₁ : D₁.IsFormalTranspose D₁' μ)
    (h₂ : D₂.IsFormalTranspose D₂' μ) (hD₂ : ∀ f, tsupport (D₂ f) ⊆ tsupport f)
    (hD₁' : ∀ g, tsupport (D₁' g) ⊆ tsupport g) :
    (D₁ ∘ₗ D₂).IsFormalTranspose (D₂' ∘ₗ D₁') μ := by
  intro f g hfg
  calc ∫ x, (D₁ ∘ₗ D₂) f x * g x ∂μ = ∫ x, D₂ f x * D₁' g x ∂μ :=
        h₁ _ _ (hfg.imp (·.mono' ((subset_tsupport _).trans (hD₂ f))) _root_.id)
    _ = ∫ x, f x * (D₂' ∘ₗ D₁') g x ∂μ :=
        h₂ _ _ (hfg.imp _root_.id (·.mono' ((subset_tsupport _).trans (hD₁' g))))

section Integrable

variable [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]

/-- Formal transposes of operators that do not enlarge supports add. -/
theorem IsFormalTranspose.add (h₁ : D₁.IsFormalTranspose D₁' μ)
    (h₂ : D₂.IsFormalTranspose D₂' μ) (hD₁ : ∀ f, tsupport (D₁ f) ⊆ tsupport f)
    (hD₂ : ∀ f, tsupport (D₂ f) ⊆ tsupport f) (hD₁' : ∀ g, tsupport (D₁' g) ⊆ tsupport g)
    (hD₂' : ∀ g, tsupport (D₂' g) ⊆ tsupport g) :
    (D₁ + D₂).IsFormalTranspose (D₁' + D₂') μ := by
  intro f g hfg
  simp only [LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply, add_mul, mul_add]
  rw [integral_add (ContMDiffMap.integrable_apply_mul_of_tsupport_subset hD₁ hfg)
      (ContMDiffMap.integrable_apply_mul_of_tsupport_subset hD₂ hfg),
    integral_add (ContMDiffMap.integrable_mul_apply_of_tsupport_subset hD₁' hfg)
      (ContMDiffMap.integrable_mul_apply_of_tsupport_subset hD₂' hfg), h₁ f g hfg, h₂ f g hfg]

/-- Formal transposes of operators that do not enlarge supports subtract. -/
theorem IsFormalTranspose.sub (h₁ : D₁.IsFormalTranspose D₁' μ)
    (h₂ : D₂.IsFormalTranspose D₂' μ) (hD₁ : ∀ f, tsupport (D₁ f) ⊆ tsupport f)
    (hD₂ : ∀ f, tsupport (D₂ f) ⊆ tsupport f) (hD₁' : ∀ g, tsupport (D₁' g) ⊆ tsupport g)
    (hD₂' : ∀ g, tsupport (D₂' g) ⊆ tsupport g) :
    (D₁ - D₂).IsFormalTranspose (D₁' - D₂') μ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add h₂.neg hD₁ (fun f ↦ by simpa using hD₂ f) hD₁' (fun g ↦ by simpa using hD₂' g)

/-- Formal transposes of operators that do not enlarge supports add. -/
theorem IsFormalTranspose.sum {ι : Type*} (s : Finset ι)
    {D D' : ι → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (h : ∀ i ∈ s, (D i).IsFormalTranspose (D' i) μ)
    (hD : ∀ i ∈ s, ∀ f, tsupport (D i f) ⊆ tsupport f)
    (hD' : ∀ i ∈ s, ∀ g, tsupport (D' i g) ⊆ tsupport g) :
    (∑ i ∈ s, D i).IsFormalTranspose (∑ i ∈ s, D' i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun f g _ ↦ by simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h hD hD'
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.1.add (ih h.2 hD.2 hD'.2) hD.1 (tsupport_sum_apply_subset s hD.2) hD'.1
      (tsupport_sum_apply_subset s hD'.2)

end Integrable

/-- Multiplication by a smooth function is its own formal transpose, for every measure. -/
theorem isFormalTranspose_mulLeft (c : C^∞⟮I, M; ℝ⟯) :
    (mulLeft ℝ c).IsFormalTranspose (mulLeft ℝ c) μ := by
  intro f g _
  simp only [mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  congr 1 with x
  ring

/-- An operator of order zero on `C^∞(M)`, that is a multiplication operator, is its own formal
transpose. -/
theorem isFormalTranspose_self_of_mem_differentialOperators_zero
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 0) :
    D.IsFormalTranspose D μ := by
  have hD1 : D = mulLeft ℝ (D 1) := LinearMap.ext fun f ↦ by
    simpa [mul_comm] using mem_differentialOperators_zero_iff.1 hD f 1
  rw [hD1]
  exact isFormalTranspose_mulLeft _

/-! ### Change of density -/

/-! ### Uniqueness -/

section Unique

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BorelSpace M]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **Uniqueness of formal transposes.** With respect to a locally finite measure that is positive
on open sets of a Hausdorff σ-compact manifold, a linear operator on `C^∞(M)` has at most one formal
transpose. -/
theorem IsFormalTranspose.unique (h₁ : D.IsFormalTranspose D₁ μ) (h₂ : D.IsFormalTranspose D₂ μ) :
    D₁ = D₂ := by
  ext g x
  -- A continuous function whose integrals against all compactly supported smooth functions vanish
  -- is zero.
  have hcont : Continuous fun y ↦ D₁ g y - D₂ g y :=
    (D₁ g).contMDiff.continuous.sub (D₂ g).contMDiff.continuous
  have hae : ∀ᵐ y ∂μ, D₁ g y - D₂ g y = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hcont.locallyIntegrable
      fun φ hφ hφc ↦ ?_
    have hφg := (h₁ ⟨φ, hφ⟩ g (.inl hφc)).symm.trans (h₂ ⟨φ, hφ⟩ g (.inl hφc))
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub, sub_eq_zero]
    · exact hφg
    all_goals exact (hφ.continuous.mul (ContMDiffMap.contMDiff _).continuous)
      |>.integrable_of_hasCompactSupport hφc.mul_right
  exact sub_eq_zero.1 (congr_fun ((hcont.ae_eq_iff_eq μ continuous_const).1 hae) x)

end Unique

/-! ### Differential operators -/

section DifferentialOperator

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]

/-- **The transpose of a commutator.** If `D'` is a formal transpose of `D`, both differential
operators, then `-[D', a]` is a formal transpose of the commutator `[D, a]` with multiplication by
`a`: multiplication operators are their own transposes and transposition reverses compositions. -/
theorem IsFormalTranspose.smulCommutator {k k' : ℕ} (h : D.IsFormalTranspose D' μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ k)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ k')
    (a : C^∞⟮I, M; ℝ⟯) :
    (TauCeti.smulCommutator ℝ a D).IsFormalTranspose (-TauCeti.smulCommutator ℝ a D') μ := by
  have ha := mulLeft_mem_differentialOperators_zero (R := ℝ) a
  have h' := (h.comp (isFormalTranspose_mulLeft a) (tsupport_differentialOperators_apply_subset ha)
      (tsupport_differentialOperators_apply_subset hD')).sub
    ((isFormalTranspose_mulLeft a).comp h (tsupport_differentialOperators_apply_subset hD)
      (tsupport_differentialOperators_apply_subset ha))
    (tsupport_differentialOperators_apply_subset (comp_mem_differentialOperators hD ha))
    (tsupport_differentialOperators_apply_subset (comp_mem_differentialOperators ha hD))
    (tsupport_differentialOperators_apply_subset (comp_mem_differentialOperators ha hD'))
    (tsupport_differentialOperators_apply_subset (comp_mem_differentialOperators hD' ha))
  convert h' using 1 <;> ext f x <;> simp [sub_eq_neg_add]

/-- The transpose of an iterated commutator: `(-1) ^ j [⋯[D', a], …, a]` is a formal transpose of
`[⋯[D, a], …, a]`, with `j` commutators. -/
theorem IsFormalTranspose.smulCommutator_pow {k k' : ℕ} (h : D.IsFormalTranspose D' μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ k)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ k')
    (a : C^∞⟮I, M; ℝ⟯) (j : ℕ) :
    ((TauCeti.smulCommutator ℝ a ^ j) D).IsFormalTranspose
      ((-1 : ℝ) ^ j • (TauCeti.smulCommutator ℝ a ^ j) D') μ := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h' := ih.smulCommutator
      (smulCommutator_pow_mem_differentialOperators (differentialOperators_mono
        (Nat.le_add_right k j) hD) a)
      (Submodule.smul_mem _ _ (smulCommutator_pow_mem_differentialOperators
        (differentialOperators_mono (Nat.le_add_right k' j) hD') a)) a
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    convert h' using 1
    ext f x
    simp [pow_succ]

variable [SigmaCompactSpace M] [BorelSpace M] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **The principal symbol of a formal transpose.** On a boundaryless manifold, if `D'` is a formal
transpose of `D`, both differential operators of order at most `m`, then
`σ(D')(ξ) = (-1) ^ m σ(D)(ξ)`. -/
theorem IsFormalTranspose.smoothPrincipalSymbol_eq [BoundarylessManifold I M] {m : ℕ}
    {D D' : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m}
    (h : (D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯).IsFormalTranspose D' μ) {x : M}
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint D' ξ =
      (-1) ^ m * smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint D ξ := by
  obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) ξ
  -- The `m`-fold commutators of `D` and `D'` with `f` have order zero, so they are their own
  -- transposes, and by uniqueness `(-1) ^ m [⋯[D', f], …, f] = [⋯[D, f], …, f]`.
  have hm : ∀ P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m,
      (TauCeti.smulCommutator ℝ f ^ m) (P : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) ∈
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 0 := fun P ↦
    smulCommutator_pow_mem_differentialOperators (by simp) f
  have heq := (h.smulCommutator_pow D.property D'.property f m).unique
    (isFormalTranspose_self_of_mem_differentialOperators_zero (hm D))
  have heq' : (TauCeti.smulCommutator ℝ f ^ m) (D' : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) =
      (-1 : ℝ) ^ m • (TauCeti.smulCommutator ℝ f ^ m) (D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) := by
    rw [← heq, smul_smul, ← mul_pow]
    simp
  rw [smoothPrincipalSymbol_mvfderiv, smoothPrincipalSymbol_mvfderiv, heq']
  simp only [LinearMap.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

end DifferentialOperator

end Manifold

section Euclidean

variable [MeasurableSpace E] {D D' D₁ D₂ D₁' D₂' : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
  {μ : Measure E}

/-! ### Directional derivatives -/

/-- **Integration by parts.** With respect to an additive Haar measure, the formal transpose of
the directional derivative `∂_v` is `-∂_v`. -/
theorem isFormalTranspose_lineDerivation [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (v : E) :
    (lineDerivation ℝ v : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯).IsFormalTranspose
      (-(lineDerivation ℝ v : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯)) μ := by
  intro f g hfg
  have hd (h : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : Differentiable ℝ h :=
    h.contMDiff.contDiff.differentiable (by simp)
  have hs := tsupport_lineDerivation_apply_subset (𝕜 := ℝ) v
  have hint := ContMDiffMap.integrable_apply_mul_of_tsupport_subset (μ := μ) hs hfg
  have hint' := ContMDiffMap.integrable_mul_apply_of_tsupport_subset (μ := μ) hs hfg
  simp only [LinearMap.neg_apply, Derivation.coeFn_coe, ContMDiffMap.coe_neg, Pi.neg_apply,
    lineDerivation_apply_apply, mul_neg, integral_neg] at hint hint' ⊢
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint hint'
    (ContMDiffMap.integrable_mul_of_hasCompactSupport hfg) (fun x _ ↦ hd f x)
    (fun x _ ↦ hd g x), neg_neg]

/-! ### Coordinate expressions -/

section Coordinates

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
  (v : ι → E)

/-- The formal transpose of the monomial `∂^α` in directional derivatives is `(-1) ^ |α| ∂^α`,
with respect to an additive Haar measure. -/
theorem isFormalTranspose_multiIndexDeriv (α : ι → ℕ) :
    (multiIndexDeriv (fun i ↦ lineDerivation ℝ (v i))
        (fun i j ↦ commute_lineDerivation (v i) (v j)) α).IsFormalTranspose
      ((-1 : ℝ) ^ (∑ i, α i) • multiIndexDeriv (fun i ↦ lineDerivation ℝ (v i))
        (fun i j ↦ commute_lineDerivation (v i) (v j)) α) μ := by
  classical
  induction α using multiIndex_induction_add_single with
  | zero => simpa using IsFormalTranspose.one (μ := μ)
  | add_single α i ih =>
    have h := ih.comp (isFormalTranspose_lineDerivation (μ := μ) (v i))
      (tsupport_lineDerivation_apply_subset (v i))
      (tsupport_smul_apply_subset (tsupport_multiIndexDeriv_apply_subset v α) _)
    have hsign : (-1 : ℝ) ^ ∑ j, (α + Pi.single i 1 : ι → ℕ) j = -(-1) ^ ∑ j, α j := by
      simp [Finset.sum_add_distrib, pow_succ]
    rw [LinearMap.neg_comp, LinearMap.comp_smul, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, ← multiIndexDeriv_add_single,
      ← multiIndexDeriv_add_single' (fun i ↦ lineDerivation ℝ (v i))] at h
    convert h using 1
    rw [hsign]
    exact neg_smul (M := Module.End ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯) _ _

/-- The formal transpose of the coordinate expression `f ↦ ∑_{|α| ≤ m} c_α ∂^α f` in directional
derivatives is `g ↦ ∑_{|α| ≤ m} (-1) ^ |α| ∂^α (c_α g)`, with respect to an additive Haar
measure. -/
theorem isFormalTranspose_coordinateOperator [DecidableEq ι] (m : ℕ)
    (c : (ι → ℕ) → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    (coordinateOperator (fun i ↦ lineDerivation ℝ (v i))
        (fun i j ↦ commute_lineDerivation (v i) (v j)) m c).IsFormalTranspose
      (∑ k ∈ Finset.range (m + 1), ∑ α ∈ piAntidiag univ k,
        (-1 : ℝ) ^ k • (multiIndexDeriv (fun i ↦ lineDerivation ℝ (v i))
          (fun i j ↦ commute_lineDerivation (v i) (v j)) α ∘ₗ mulLeft ℝ (c α))) μ := by
  rw [coordinateOperator_eq_sum_mulLeft]
  have hmul (a : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
      tsupport (mulLeft ℝ a f) ⊆ tsupport f :=
    tsupport_mulLeft_apply_subset a f
  have hterm (α : ι → ℕ) : ∀ f, tsupport ((mulLeft ℝ (c α) ∘ₗ
      multiIndexDeriv (fun i ↦ lineDerivation ℝ (v i))
        (fun i j ↦ commute_lineDerivation (v i) (v j)) α) f) ⊆ tsupport f :=
    fun f ↦ (hmul _ _).trans (tsupport_multiIndexDeriv_apply_subset v α f)
  have hterm' (k : ℕ) (α : ι → ℕ) : ∀ g, tsupport (((-1 : ℝ) ^ k •
      (multiIndexDeriv (fun i ↦ lineDerivation ℝ (v i))
        (fun i j ↦ commute_lineDerivation (v i) (v j)) α ∘ₗ mulLeft ℝ (c α))) g) ⊆
      tsupport g :=
    tsupport_smul_apply_subset (fun g ↦ (tsupport_multiIndexDeriv_apply_subset v α
      (mulLeft ℝ (c α) g)).trans (hmul _ g)) _
  refine IsFormalTranspose.sum _ (fun k _ ↦ IsFormalTranspose.sum _ (fun α hα ↦ ?_)
    (fun α _ ↦ hterm α) (fun α _ ↦ hterm' k α))
    (fun k _ ↦ tsupport_sum_apply_subset _ fun α _ ↦ hterm α)
    (fun k _ ↦ tsupport_sum_apply_subset _ fun α _ ↦ hterm' k α)
  rw [mem_piAntidiag] at hα
  have h := (isFormalTranspose_mulLeft (μ := μ) (c α)).comp
    (isFormalTranspose_multiIndexDeriv (μ := μ) v α)
    (tsupport_multiIndexDeriv_apply_subset v α) (hmul _)
  rwa [hα.1, LinearMap.smul_comp] at h

end Coordinates

/-! ### The formal transpose of a differential operator -/

section DifferentialOperator

variable [FiniteDimensional ℝ E] [BorelSpace E] {m k : ℕ}

/-- **Existence of formal transposes.** A differential operator of order at most `m` on `C^∞(E)`
has a formal transpose of order at most `m`, the same for every additive Haar measure. -/
theorem exists_isFormalTranspose_of_mem_differentialOperators
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m) :
    ∃ D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m,
      ∀ (μ : Measure E) [μ.IsAddHaarMeasure], D.IsFormalTranspose D' μ := by
  set b := Module.finBasis ℝ E
  set c := coordinateCoeff b.smoothCoord D
  refine ⟨_, sum_smul_multiIndexDeriv_comp_mulLeft_mem_differentialOperators
    (fun i ↦ lineDerivation ℝ (b i)) (fun i j ↦ commute_lineDerivation (b i) (b j)) m
    (fun k ↦ (-1) ^ k) c,
    fun μ _ ↦ ?_⟩
  have h := isFormalTranspose_coordinateOperator (μ := μ) b m c
  rwa [← b.eq_coordinateOperator_coordinateCoeff hD] at h

variable (μ : Measure E) [μ.IsAddHaarMeasure]
  (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯
    C^∞⟮𝓘(ℝ, E), E; ℝ⟯ m)
include hD

end DifferentialOperator

section Examples

variable [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

end Examples

end Euclidean

end LinearMap
