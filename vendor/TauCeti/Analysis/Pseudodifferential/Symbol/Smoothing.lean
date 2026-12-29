/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Smoothing.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Comp
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality

/-!
# Smoothing symbols

A symbol is *smoothing* (`TauCeti.Symbol.IsSmoothing`), or of order `-∞`, if its coefficient is a
symbol of every real order. Smoothing symbols are closed under the linear operations, order
inclusions, and spatial and frequency derivatives, and they form a two-sided ideal under pointwise
composition (`TauCeti.Symbol.IsSmoothing.comp_right`, `TauCeti.Symbol.IsSmoothing.comp_left`).

A smooth coefficient vanishing at all large frequencies is smoothing
(`TauCeti.Symbol.ofBoundedFrequencySupport`,
`TauCeti.Symbol.isSmoothing_ofBoundedFrequencySupport`,
`TauCeti.Symbol.isSmoothing_of_coefficient_eq_zero`), also when the radius beyond which it vanishes
depends on the compact set of positions
(`TauCeti.Symbol.isSmoothing_of_forall_isCompact_coefficient_eq_zero`), with uniform estimates for
compact families (`TauCeti.Symbol.exists_bound_of_continuous_iteratedFDeriv_of_eq_zero`).

In positive dimension a nonzero constant is a symbol of no negative order
(`TauCeti.Symbol.not_exists_coefficient_eq_const`) and hence not smoothing
(`TauCeti.Symbol.isSmoothing_const_iff`). On `ℝ⁰`, where the only frequency is `0`, every symbol is
smoothing (`TauCeti.Symbol.isSmoothing_of_dim_eq_zero`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.15).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1.
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' : ℝ}

/-- A symbol is *smoothing*, or of order `-∞`, if its coefficient is a symbol of every real order:
the smoothing symbols are the intersection of all the classes `S^m_{1,0}`. -/
def IsSmoothing (a : Symbol n V W m) : Prop :=
  ∀ m' : ℝ, ∃ b : Symbol n V W m', b.coefficient = a.coefficient

/-- A symbol is smoothing exactly when its coefficient satisfies the symbol estimates of every real
order. -/
theorem isSmoothing_iff {a : Symbol n V W m} :
    a.IsSmoothing ↔ ∀ m' : ℝ, ∃ b : Symbol n V W m', b.coefficient = a.coefficient := Iff.rfl

/-- The estimates characterizing smoothing symbols: a symbol is smoothing exactly when, for every
real order `m'`, every compact set `K` of positions and all words `α` and `β`, the mixed derivative
`∂_x^α ∂_ξ^β a(x, ξ)` is bounded by `C ⟨ξ⟩^(m' - |β|)` for all `x ∈ K` and all frequencies `ξ`,
with a constant `C` depending on `m'`, `K`, `α` and `β`. -/
theorem isSmoothing_iff_forall_exists_bound {a : Symbol n V W m} :
    a.IsSmoothing ↔ ∀ m' : ℝ, ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  refine ⟨fun h m' K hK α β => ?_, fun h m' => ⟨⟨a.coefficient, a.contDiff_coefficient, h m'⟩, rfl⟩⟩
  obtain ⟨b, hb⟩ := h m'
  exact hb ▸ b.exists_bound K hK α β

/-- A symbol with the coefficient of a smoothing symbol, possibly of another order, is smoothing. -/
theorem IsSmoothing.of_coefficient_eq {a : Symbol n V W m} {b : Symbol n V W m'}
    (ha : a.IsSmoothing) (h : b.coefficient = a.coefficient) : b.IsSmoothing :=
  fun m'' => (ha m'').imp fun _ hc => hc.trans h.symm

@[simp]
theorem isSmoothing_zero : (0 : Symbol n V W m).IsSmoothing := fun _ => ⟨0, rfl⟩

theorem IsSmoothing.neg {a : Symbol n V W m} (ha : a.IsSmoothing) : (-a).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  exact ⟨-a', by simp [ha']⟩

theorem IsSmoothing.inclusion {a : Symbol n V W m} (ha : a.IsSmoothing) (h : m ≤ m') :
    (inclusion h a).IsSmoothing :=
  fun m'' => (ha m'').imp fun _ hb => by rw [hb, coefficient_inclusion]

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- **Uniform estimates for compact families vanishing at large frequencies.** Smooth `f y`, for `y`
in a compact `Y`, with jointly continuous jets, vanishing on each compact `K` of positions beyond a
radius `R_K` independent of `y`, satisfy the estimates of every order on `K`, uniformly in `y`. -/
theorem exists_bound_of_continuous_iteratedFDeriv_of_eq_zero {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {f : Y → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hf : ∀ y, ContDiff ℝ ∞ (f y)) (hjets : ∀ k : ℕ, Continuous
      (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦ iteratedFDeriv ℝ k (f p.1) p.2))
    (hR : ∀ K : Set (CoordinateSpace n), IsCompact K →
      ∃ R, ∀ y, ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ → f y (x, ξ) = 0)
    (m : ℝ) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (f y) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  -- With `R` for the `1`-neighbourhood of `K`, `f y` vanishes near `(x, ξ)` if `x ∈ K`, `‖ξ‖ > R`.
  obtain ⟨R, hR⟩ := hR _ (hK.cthickening (r := 1))
  have hw : Continuous fun p : Y × (CoordinateSpace n × CoordinateSpace n) =>
      (1 + ‖p.2.2‖ ^ 2) ^ ((m - β.length) / 2) :=
    (continuous_const.add (continuous_snd.snd.norm.pow 2)).rpow_const fun p =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖p.2.2‖ ^ 2).ne'
  obtain ⟨M, hM⟩ := (isCompact_univ.prod (hK.prod (isCompact_closedBall 0 R)))
    |>.exists_bound_of_continuousOn ((hjets (α.length + β.length)).norm.div
      hw fun p => (rpow_weight_pos p.2.2 _).ne').continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y x hx ξ => ?_⟩
  rcases le_or_gt ‖ξ‖ R with hξ | hξ
  · have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (hM (y, x, ξ) ⟨Set.mem_univ _, hx, mem_closedBall_zero_iff.2 hξ⟩))
    rw [Pi.div_apply, div_le_iff₀ (rpow_weight_pos ξ _)] at h
    exact (norm_mixedDeriv_le α β ((hf y).of_le (by simp)) x ξ).trans
      (h.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (rpow_weight_pos ξ _).le))
  · have hzero : f y =ᶠ[nhds (x, ξ)] 0 := by
      filter_upwards [prod_mem_nhds (mem_nhdsSet_iff_forall.1 (Metric.cthickening_mem_nhdsSet K
        one_pos) x hx) ((isOpen_lt continuous_const continuous_norm).mem_nhds hξ)] with q hq
      exact hR y q.1 hq.1 q.2 hq.2.le
    rw [hzero.mixedDeriv_eq, mixedDeriv_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) (rpow_weight_pos ξ _).le

/-- A smooth coefficient vanishing at every frequency of norm at least `R`, such as the difference
of two cut-off expansions, is a symbol of every order `m`. -/
def ofBoundedFrequencySupport (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hf : ContDiff ℝ ∞ f) (R : ℝ) (hR : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = 0) : Symbol n V W m where
  coefficient := f
  contDiff_coefficient := hf
  exists_bound _ hK α β := (exists_bound_of_continuous_iteratedFDeriv_of_eq_zero (Y := Unit)
    (fun _ => hf) (fun _ => (hf.continuous_iteratedFDeriv (by simp)).comp continuous_snd)
    (fun _ _ => ⟨R, fun _ x _ ξ hξ => hR x ξ hξ⟩) m hK α β).imp fun _ h => ⟨h.1, h.2 ()⟩

@[simp]
theorem coefficient_ofBoundedFrequencySupport
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f) (R : ℝ)
    (hR : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = 0) :
    (ofBoundedFrequencySupport f hf R hR : Symbol n V W m).coefficient = f := (rfl)

/-- A symbol vanishing at all large frequencies is smoothing. -/
@[simp]
theorem isSmoothing_ofBoundedFrequencySupport
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f) (R : ℝ)
    (hR : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = 0) :
    (ofBoundedFrequencySupport f hf R hR : Symbol n V W m).IsSmoothing :=
  fun _ => ⟨ofBoundedFrequencySupport f hf R hR, rfl⟩

/-- A symbol is smoothing if on every compact set `K` of positions it vanishes at all frequencies
of norm at least some radius `R_K`. The radius may grow with `K`, as it does for the difference
`χ(L(x) ξ) - χ(ξ)` of a frequency cutoff and its composition with a position-dependent linear
change of frequency `L(x)`. -/
theorem isSmoothing_of_forall_isCompact_coefficient_eq_zero {a : Symbol n V W m}
    (ha : ∀ K : Set (CoordinateSpace n), IsCompact K →
      ∃ R, ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = 0) : a.IsSmoothing :=
  isSmoothing_iff_forall_exists_bound.2 fun m' _ hK α β =>
    (exists_bound_of_continuous_iteratedFDeriv_of_eq_zero (fun _ : Unit => a.contDiff_coefficient)
      (fun _ => (a.contDiff_coefficient.continuous_iteratedFDeriv (by simp)).comp continuous_snd)
      (fun K hK => (ha K hK).imp fun _ h _ => h) m' hK α β).imp fun _ h => ⟨h.1, h.2 ()⟩

/-- A symbol vanishing at every frequency of norm at least `R` is smoothing. -/
theorem isSmoothing_of_coefficient_eq_zero {a : Symbol n V W m} (R : ℝ)
    (ha : ∀ x ξ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = 0) : a.IsSmoothing :=
  isSmoothing_of_forall_isCompact_coefficient_eq_zero fun _ _ => ⟨R, fun x _ ξ hξ => ha x ξ hξ⟩

/-- A smooth coefficient that agrees with a symbol `b` of order `m` at all frequencies of norm at
least `R` is itself a symbol of order `m`: the difference vanishes at large frequencies. -/
theorem exists_coefficient_eq_of_forall_le_norm
    {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (b : Symbol n V W m) (R : ℝ) (h : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = b.coefficient (x, ξ)) :
    ∃ c : Symbol n V W m, c.coefficient = f :=
  ⟨b + ofBoundedFrequencySupport (f - b.coefficient) (hf.sub b.contDiff_coefficient) R
    fun x ξ hξ => sub_eq_zero.2 (h x ξ hξ), by simp⟩

/-- **Symbols on `ℝ⁰` are smoothing.** The only frequency is `0`, where `⟨ξ⟩ = 1`, so the estimates
of every order hold with the same constants. -/
theorem isSmoothing_of_dim_eq_zero (hn : n = 0) (a : Symbol n V W m) : a.IsSmoothing := by
  subst hn
  refine isSmoothing_iff_forall_exists_bound.2 fun m' K hK α β ↦ ?_
  obtain rfl : α = [] := List.eq_nil_iff_forall_not_mem.2 fun i ↦ i.elim0
  obtain rfl : β = [] := List.eq_nil_iff_forall_not_mem.2 fun i ↦ i.elim0
  obtain ⟨C, hC0, hC⟩ := a.exists_bound K hK [] []
  exact ⟨C, hC0, fun x hx ξ ↦ by simpa [Subsingleton.elim ξ 0] using hC x hx ξ⟩


end Symbol

end TauCeti
