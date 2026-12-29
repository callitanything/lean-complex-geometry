/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/HomogeneousSymbol.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# Homogeneous symbols

A *homogeneous symbol of degree `m`* is a map `a : X × E → (V →L[ℂ] W)` of a position `x` and a
frequency `ξ` that is smooth away from `ξ = 0` and positively homogeneous of real degree `m` in
the frequency: `a (x, t • ξ) = t ^ m • a (x, ξ)` for every `t > 0`. These are the terms
`aₘ₋ⱼ` of a classical symbol `a ∼ ∑ⱼ χ(ξ) aₘ₋ⱼ(x, ξ)`; the leading one is its principal symbol.

A homogeneous term of degree `m` need not extend continuously to `ξ = 0` (think of
`ξ / ‖ξ‖`, of degree `0`), so its value there is a convention: `TauCeti.HomogeneousSymbol` fixes
it to be zero, which makes the carrier extensional on its coefficient, and `HomogeneousSymbol.mk'`
builds a homogeneous symbol from a function given only away from `ξ = 0`. A nonzero
homogeneous symbol has only one degree (`HomogeneousSymbol.degree_eq_of_coefficient_eq`).

The file develops:

* the module structure on homogeneous symbols of a fixed degree, over every scalar ring acting
  on `V →L[ℂ] W` compatibly with `ℝ` (in particular `ℝ` and `ℂ`), with the joint continuity and
  smoothness of straight lines `s ↦ (1 - s) a + s b`
  (`HomogeneousSymbol.continuousOn_coefficient_lineMap`,
  `HomogeneousSymbol.contDiffOn_coefficient_lineMap`),
  and the pointwise composition `HomogeneousSymbol.comp`, which adds degrees and has the identity
  symbol `HomogeneousSymbol.id` of degree `0` as its unit;
* transport along an equality of degrees (`HomogeneousSymbol.castDegree`);
* the symbol `HomogeneousSymbol.ofLinear` of degree `1` given by a continuous real-linear function
  of the frequency, as for first-order operators with constant coefficients;
* the degree-zero symbol `HomogeneousSymbol.ofPositiveBranch` on the real frequency line, with a
  smooth operator-valued coefficient on the positive ray and zero elsewhere;
* the pullback `HomogeneousSymbol.compPosition` of the position along a smooth map, which keeps
  the degree and in particular restricts a symbol to a set of positions, and the linear change
  of variables `HomogeneousSymbol.compProdMap`, `(x, ξ) ↦ a(P x, Q ξ)` for a linear map `P` and a
  linear isomorphism `Q`;
* the image `HomogeneousSymbol.map Φ a`, `(x, ξ) ↦ Φ (a (x, ξ))`, under a continuous real-linear
  map `Φ` of the coefficient spaces, of the same degree;
* the growth bound `HomogeneousSymbol.exists_norm_coefficient_le`: on a compact set of positions,
  `‖a (x, ξ)‖ ≤ C ‖ξ‖ ^ m`, for a proper (for instance finite-dimensional) frequency space; for
  positive degree this makes a homogeneous symbol, with its value `0` at the zero frequency,
  continuous on all of `X × E` (`HomogeneousSymbol.continuous_coefficient`), while a nonzero symbol
  of nonpositive degree is discontinuous at the zero frequency
  (`HomogeneousSymbol.continuous_coefficient_iff`);
* on an inner product space, the symbol `HomogeneousSymbol.normRpow`, which is `‖ξ‖ ^ m` times
  the identity and is homogeneous of every real degree `m`, and the homogeneous extension
  `HomogeneousSymbol.ofSphere m g`, equal to `‖ξ‖ ^ m • g (x, ‖ξ‖⁻¹ • ξ)` at `ξ ≠ 0`, of a map `g`
  smooth off the zero frequency; only the values of `g` on the unit sphere matter
  (`HomogeneousSymbol.ofSphere_congr`), and every homogeneous symbol is the extension of its own
  coefficient (`HomogeneousSymbol.ofSphere_coefficient`);
* between Hilbert spaces, the pointwise adjoint `HomogeneousSymbol.adjoint`,
  `(x, ξ) ↦ a (x, ξ)†`, of the same degree; it reverses composition
  (`HomogeneousSymbol.adjoint_comp`).

Spatial and frequency derivatives are developed in
`TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Deriv`, higher Fréchet and mixed coordinate
derivatives in `TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.IteratedFDeriv`, and cut-off
terms `χ(ξ) • a(x, ξ)` with their symbol estimates in
`TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Cutoff`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2.
* The positive-branch construction adapts the half-line argument in `PeriodicFourierSymbol.lean`
  and `CircleFourierPseudodifferential.lean` of Alpha Squared Labs and Codex's
  [Lean-Atiyah-Singer](https://github.com/alpha-squared-labs/Lean-Atiyah-Singer) formalization.
-/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace TauCeti

/-- A homogeneous symbol of real degree `m`: a map `X × E → (V →L[ℂ] W)` of a position and a
frequency that vanishes at the zero frequency, is smooth away from it, and is positively
homogeneous of degree `m` in the frequency. -/
@[ext]
structure HomogeneousSymbol (X E V W : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (m : ℝ) where
  /-- The value at a position and a frequency. -/
  coefficient : X × E → V →L[ℂ] W
  zero_covector : ∀ x, coefficient (x, 0) = 0
  contDiffOn_coefficient : ContDiffOn ℝ ∞ coefficient {p | p.2 ≠ 0}
  homogeneous : ∀ x ξ (t : ℝ), 0 < t → coefficient (x, t • ξ) = t ^ m • coefficient (x, ξ)

attribute [simp] HomogeneousSymbol.zero_covector

namespace HomogeneousSymbol

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' : ℝ}

/-- Homogeneous symbols are determined by their values at nonzero frequencies. -/
theorem ext_of_ne_zero {a b : HomogeneousSymbol X E V W m}
    (h : ∀ x ξ, ξ ≠ 0 → a.coefficient (x, ξ) = b.coefficient (x, ξ)) : a = b := by
  ext1
  funext ⟨x, ξ⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · exact h x ξ hξ

/-- Rescaling the frequency by `t > 0` rescales the norm of a homogeneous symbol of degree `m` by
`t ^ m`. -/
theorem norm_homogeneous (a : HomogeneousSymbol X E V W m) (x : X) (ξ : E) {t : ℝ} (ht : 0 < t) :
    ‖a.coefficient (x, t • ξ)‖ = t ^ m * ‖a.coefficient (x, ξ)‖ := by
  rw [a.homogeneous x ξ t ht, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le m)]

/-- A homogeneous symbol of degree `m` bounded at a position `x` by `C ⟨ξ⟩ ^ m'` at all
frequencies of norm at least `R`, for some `m' < m`, vanishes at `x`: homogeneity transports the
extra decay at large frequencies to every frequency. -/
theorem coefficient_eq_zero_of_norm_le {m' : ℝ} (hm : m' < m) (a : HomogeneousSymbol X E V W m)
    {x : X} {C R : ℝ} (h : ∀ ξ : E, R ≤ ‖ξ‖ → ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m' / 2))
    (ξ : E) : a.coefficient (x, ξ) = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact a.zero_covector x
  rw [← norm_le_zero_iff]
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set D := max C 0 * 2 ^ (|m'| / 2) * ‖ξ‖ ^ m'
  -- For large `t`, homogeneity at `t • ξ` and the bound there give
  -- `t ^ m ‖a (x, ξ)‖ ≤ D t ^ m'`.
  have key : ∀ᶠ t in atTop, ‖a.coefficient (x, ξ)‖ ≤ D * t ^ (m' - m) := by
    filter_upwards [eventually_ge_atTop (max R 1 / ‖ξ‖), eventually_gt_atTop 0] with t ht ht0
    have htξ : max R 1 ≤ ‖t • ξ‖ := by
      rwa [norm_smul, Real.norm_of_nonneg ht0.le, ← div_le_iff₀ hξ0]
    have h' := (h (t • ξ) (le_of_max_le_left htξ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hw := Real.one_add_sq_rpow_le_two_rpow_mul_abs_rpow (t := ‖t • ξ‖)
      (by rw [abs_norm]; exact le_of_max_le_right htξ) m'
    rw [abs_norm] at hw
    rw [a.norm_homogeneous x ξ ht0] at h'
    simp only [norm_smul, Real.norm_of_nonneg ht0.le, Real.mul_rpow ht0.le hξ0.le] at h' hw
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos ht0 m)
    calc t ^ m * ‖a.coefficient (x, ξ)‖
        ≤ max C 0 * (2 ^ (|m'| / 2) * (t ^ m' * ‖ξ‖ ^ m')) :=
          h'.trans (mul_le_mul_of_nonneg_left hw (le_max_right C 0))
      _ = t ^ m * (D * t ^ (m' - m)) := by
          rw [Real.rpow_sub ht0]
          field_simp
          ring
  have hlim : Tendsto (fun t : ℝ => D * t ^ (m' - m)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (by linarith : 0 < m - m')).const_mul D
  exact ge_of_tendsto hlim key

section Regularity

variable (a : HomogeneousSymbol X E V W m)

theorem contDiffAt_coefficient {p : X × E} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ a.coefficient p :=
  a.contDiffOn_coefficient.contDiffAt ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds hp)

theorem differentiableAt_coefficient {p : X × E} (hp : p.2 ≠ 0) :
    DifferentiableAt ℝ a.coefficient p :=
  (a.contDiffAt_coefficient hp).differentiableAt (by simp)

theorem continuousOn_coefficient : ContinuousOn a.coefficient {p | p.2 ≠ 0} :=
  a.contDiffOn_coefficient.continuousOn

end Regularity

section mk'

open Classical in
/-- The homogeneous symbol of degree `m` defined by a function `f` that is smooth and positively
homogeneous of degree `m` away from the zero frequency; its value at the zero frequency is set
to zero, whatever `f` does there. -/
noncomputable def mk' (f : X × E → V →L[ℂ] W) (hf : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0})
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ)) :
    HomogeneousSymbol X E V W m where
  coefficient p := if p.2 = 0 then 0 else f p
  zero_covector _ := by simp
  contDiffOn_coefficient := hf.congr fun _ hp ↦ by simp_all
  homogeneous x ξ t ht := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp [hξ, smul_ne_zero ht.ne' hξ, hhom x ξ hξ t ht]

@[simp]
theorem coefficient_mk'_of_ne_zero (f : X × E → V →L[ℂ] W) (hf : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0})
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ)) {x : X} {ξ : E}
    (hξ : ξ ≠ 0) : (mk' f hf hhom).coefficient (x, ξ) = f (x, ξ) := by
  simp [mk', hξ]

end mk'

/-! ### The vector space of homogeneous symbols of a fixed degree -/

instance : Zero (HomogeneousSymbol X E V W m) :=
  ⟨⟨0, fun _ ↦ rfl, contDiffOn_const, fun _ _ _ _ ↦ by simp⟩⟩

instance : Add (HomogeneousSymbol X E V W m) :=
  ⟨fun a b ↦ ⟨a.coefficient + b.coefficient, fun _ ↦ by simp,
    a.contDiffOn_coefficient.add b.contDiffOn_coefficient,
    fun x ξ t ht ↦ by simp [a.homogeneous x ξ t ht, b.homogeneous x ξ t ht]⟩⟩

instance : Neg (HomogeneousSymbol X E V W m) :=
  ⟨fun a ↦ ⟨-a.coefficient, fun _ ↦ by simp, a.contDiffOn_coefficient.neg,
    fun x ξ t ht ↦ by simp [a.homogeneous x ξ t ht]⟩⟩

instance : Sub (HomogeneousSymbol X E V W m) :=
  ⟨fun a b ↦ ⟨a.coefficient - b.coefficient, fun _ ↦ by simp,
    a.contDiffOn_coefficient.sub b.contDiffOn_coefficient,
    fun x ξ t ht ↦ by simp [a.homogeneous x ξ t ht, b.homogeneous x ξ t ht, smul_sub]⟩⟩

instance {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)] [SMulCommClass ℝ R (V →L[ℂ] W)]
    [ContinuousConstSMul R (V →L[ℂ] W)] : SMul R (HomogeneousSymbol X E V W m) :=
  ⟨fun c a ↦ ⟨c • a.coefficient, fun _ ↦ by simp, a.contDiffOn_coefficient.const_smul c,
    fun x ξ t ht ↦ by
      simp only [Pi.smul_apply, a.homogeneous x ξ t ht]
      exact (smul_comm (t ^ m) c _).symm⟩⟩

@[simp]
theorem coefficient_zero : (0 : HomogeneousSymbol X E V W m).coefficient = 0 :=
  (rfl)

@[simp]
theorem coefficient_add (a b : HomogeneousSymbol X E V W m) :
    (a + b).coefficient = a.coefficient + b.coefficient :=
  (rfl)

@[simp]
theorem coefficient_neg (a : HomogeneousSymbol X E V W m) : (-a).coefficient = -a.coefficient :=
  (rfl)

@[simp]
theorem coefficient_sub (a b : HomogeneousSymbol X E V W m) :
    (a - b).coefficient = a.coefficient - b.coefficient :=
  (rfl)

@[simp]
theorem coefficient_smul {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (c : R)
    (a : HomogeneousSymbol X E V W m) : (c • a).coefficient = c • a.coefficient :=
  (rfl)

theorem coefficient_injective :
    Function.Injective (coefficient : HomogeneousSymbol X E V W m → X × E → V →L[ℂ] W) :=
  fun _ _ ↦ HomogeneousSymbol.ext

instance : AddCommGroup (HomogeneousSymbol X E V W m) :=
  coefficient_injective.addCommGroup _ coefficient_zero coefficient_add coefficient_neg
    coefficient_sub (fun _ _ ↦ coefficient_smul _ _) (fun _ _ ↦ coefficient_smul _ _)

instance {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)] [SMulCommClass ℝ R (V →L[ℂ] W)]
    [ContinuousConstSMul R (V →L[ℂ] W)] : Module R (HomogeneousSymbol X E V W m) :=
  coefficient_injective.module R
    { toFun := coefficient, map_zero' := coefficient_zero, map_add' := coefficient_add }
    coefficient_smul

@[simp]
theorem coefficient_sum {ι : Type*} (s : Finset ι) (f : ι → HomogeneousSymbol X E V W m) :
    (∑ i ∈ s, f i).coefficient = ∑ i ∈ s, (f i).coefficient :=
  map_sum (AddMonoidHom.mk' coefficient coefficient_add) f s

/-! ### Changing the degree -/

/-- Transport a homogeneous symbol along an equality of degrees, for instance to identify the
degrees `m' + m - 1` and `m' - 1 + m`, which are equal but not definitionally so. -/
def castDegree (h : m = m') (a : HomogeneousSymbol X E V W m) : HomogeneousSymbol X E V W m' where
  coefficient := a.coefficient
  zero_covector := a.zero_covector
  contDiffOn_coefficient := a.contDiffOn_coefficient
  homogeneous := h ▸ a.homogeneous

@[simp]
theorem coefficient_castDegree (h : m = m') (a : HomogeneousSymbol X E V W m) :
    (a.castDegree h).coefficient = a.coefficient :=
  (rfl)

@[simp]
theorem castDegree_rfl (a : HomogeneousSymbol X E V W m) : a.castDegree rfl = a :=
  (rfl)

@[simp]
theorem castDegree_castDegree {m'' : ℝ} (h : m = m') (h' : m' = m'')
    (a : HomogeneousSymbol X E V W m) :
    (a.castDegree h).castDegree h' = a.castDegree (h.trans h') :=
  (rfl)

/-- In a family `a i` of homogeneous symbols whose degrees depend on the index, the coefficient of
`a i` depends only on the value of `i`, although the types of `a i` and `a i'` differ. -/
theorem coefficient_congr_index {ι : Type*} {d : ι → ℝ}
    (a : (i : ι) → HomogeneousSymbol X E V W (d i)) {i i' : ι} (h : i = i') :
    (a i).coefficient = (a i').coefficient := by
  subst h
  rfl

/-! Transport along an equality of degrees commutes with the vector space operations. -/

@[simp]
theorem castDegree_zero (h : m = m') :
    (0 : HomogeneousSymbol X E V W m).castDegree h = 0 :=
  (rfl)

@[simp]
theorem castDegree_add (h : m = m') (a b : HomogeneousSymbol X E V W m) :
    (a + b).castDegree h = a.castDegree h + b.castDegree h :=
  (rfl)

@[simp]
theorem castDegree_smul {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (h : m = m') (c : R)
    (a : HomogeneousSymbol X E V W m) : (c • a).castDegree h = c • a.castDegree h :=
  (rfl)

/-! ### Composition -/

/-- The pointwise composition of homogeneous symbols of degrees `m'` and `m` is a homogeneous
symbol of degree `m' + m`. -/
def comp (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    HomogeneousSymbol X E V U (m' + m) where
  coefficient p := (b.coefficient p).comp (a.coefficient p)
  zero_covector x := by simp
  contDiffOn_coefficient :=
    -- Composition of `ℂ`-linear maps, viewed as a continuous `ℝ`-bilinear map.
    ((((ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ).contDiff.comp_contDiffOn
      b.contDiffOn_coefficient).clm_apply a.contDiffOn_coefficient).congr fun _ _ ↦ by simp
  homogeneous x ξ t ht := by
    ext v
    simp [b.homogeneous x ξ t ht, a.homogeneous x ξ t ht, smul_smul, Real.rpow_add ht, mul_comm]

@[simp]
theorem coefficient_comp (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m)
    (p : X × E) : (b.comp a).coefficient p = (b.coefficient p).comp (a.coefficient p) :=
  (rfl)

/-! ### Pullback in the position -/

section CompPosition

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- Pullback in the position along a smooth map `g`: the coefficient `a (g y, ξ)` is again
homogeneous of degree `m`. It restricts the symbol to the positions in the range of `g`, read in
the parameter of `g`. -/
def compPosition (a : HomogeneousSymbol X E V W m) (g : Y → X) (hg : ContDiff ℝ ∞ g) :
    HomogeneousSymbol Y E V W m where
  coefficient p := a.coefficient (g p.1, p.2)
  zero_covector y := a.zero_covector (g y)
  contDiffOn_coefficient :=
    a.contDiffOn_coefficient.comp ((hg.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp ↦ hp
  homogeneous y ξ t ht := a.homogeneous (g y) ξ t ht

@[simp]
theorem coefficient_compPosition (a : HomogeneousSymbol X E V W m) (g : Y → X)
    (hg : ContDiff ℝ ∞ g) (p : Y × E) :
    (a.compPosition g hg).coefficient p = a.coefficient (g p.1, p.2) :=
  (rfl)

variable (g : Y → X) (hg : ContDiff ℝ ∞ g)

end CompPosition

/-! ### Linear change of variables -/

section CompProdMap

variable {X' X'' E' E'' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup X''] [NormedSpace ℝ X''] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']

variable (P : X' →L[ℝ] X) (Q : E' ≃L[ℝ] E)

end CompProdMap

/-! ### Images under maps of the coefficient spaces -/

section Map

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : HomogeneousSymbol X E V W m)

/-- The image `(x, ξ) ↦ Φ (a (x, ξ))` of a homogeneous symbol under a continuous real-linear map
`Φ` of the coefficient spaces is a homogeneous symbol of the same degree. For instance, a scalar
symbol `p` gives the symbol `p · Id` with values in the endomorphisms of any space. -/
def map : HomogeneousSymbol X E V' W' m where
  coefficient := Φ ∘ a.coefficient
  zero_covector x := by simp
  contDiffOn_coefficient := Φ.contDiff.comp_contDiffOn a.contDiffOn_coefficient
  homogeneous x ξ t ht := by simp [a.homogeneous x ξ t ht]

@[simp]
theorem coefficient_map (p : X × E) : (a.map Φ).coefficient p = Φ (a.coefficient p) :=
  (rfl)

@[simp]
protected theorem map_zero : (0 : HomogeneousSymbol X E V W m).map Φ = 0 := by
  ext1; funext p; simp

end Map

/-! ### Growth bounds and continuity at the zero frequency -/

section Growth

variable (a : HomogeneousSymbol X E V W m)

end Growth

end HomogeneousSymbol

/-! ### Powers of the frequency norm -/

namespace HomogeneousSymbol

variable (X : Type*) {E : Type*} (V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

end HomogeneousSymbol

/-! ### Homogeneous extension from the unit sphere -/

namespace HomogeneousSymbol

variable {X E V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

end HomogeneousSymbol

/-! ### Pointwise adjoints -/

namespace HomogeneousSymbol

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m m' : ℝ}

end HomogeneousSymbol

end TauCeti
