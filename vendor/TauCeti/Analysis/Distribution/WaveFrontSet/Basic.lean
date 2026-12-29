/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/WaveFrontSet/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The wave front set of a distribution

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` and
`T : 𝓓'(Ω, ℂ)` a complex distribution. Cutting `T` off by a test function `φ` gives a compactly
supported distribution `φ T`, whose Fourier transform is the function `η ↦ T (φ e_η)`, where
`e_η x = 𝐞 (-⟪x, η⟫)` is the character of Mathlib's Fourier transform. This file works directly
with that function, `Distribution.localFourier T φ`, defined through the complex-linear extension
`Distribution.complexPairing` of `T` to complex test functions.

A distribution is smooth near `x` exactly when such localized Fourier transforms decay rapidly in
every direction. The **wave front set** records the directions in which this fails: `T` is
*microlocally smooth* at `(x, ξ)` if some test function `φ` with `φ x ≠ 0` has localized Fourier
transform rapidly decreasing in an open cone containing `ξ`, and the wave front set
`Distribution.waveFrontSet T` consists of the `(x, ξ)` with `x ∈ Ω` and `ξ ≠ 0` at which `T` is
not microlocally smooth.

## Main declarations

* `Distribution.localFourier T φ`: the Fourier transform `η ↦ T (φ e_η)` of `φ T`; it is
  continuous (`Distribution.continuous_localFourier`) and converges uniformly on compact sets of
  frequencies when `T` converges in `𝓓'(Ω, ℂ)` (`Distribution.tendstoUniformlyOn_localFourier`).
* `Distribution.IsMicrolocallySmoothAt T x ξ`: microlocal smoothness at `(x, ξ)`.
* `Distribution.waveFrontSet T`: the wave front set.

## Main results

* `Distribution.isOpen_setOf_isMicrolocallySmoothAt`, `Distribution.isOpen_diff_waveFrontSet`:
  the wave front set is closed in `Ω × (E \ {0})`.
* `Distribution.isClosed_insert_zero_image_snd_waveFrontSet_inter`: the frequencies of the wave
  front set over a compact set, together with `0`, form a closed set.
* `Distribution.eventually_forall_mem_waveFrontSet_imp_mem`: the frequencies of the wave front
  set at points near `x` stay in any open neighbourhood of those at `x` with conic complement.
* `Distribution.smul_mem_waveFrontSet_iff`: it is conic in the frequency variable.
* `Distribution.waveFrontSet_subset_dsupport`: it lies over the support of `T`.
* `Distribution.localFourier_eq_of_complexPairing_eq`: multiplication operators commute with
  modulation of the cutoff by the Fourier atom.
* `Distribution.localFourier_smulLeftCLM`, `Distribution.localFourier_smulLeftCLMOfContDiffOn`,
  `Distribution.localFourier_restrictCLM`: the localized Fourier transforms of a smooth multiple,
  also by a function smooth on `Ω` only, and of a restriction, as localized Fourier transforms of
  `T` with modified cutoffs.
* `Distribution.waveFrontSet_smul`, `Distribution.waveFrontSet_conj`: nonzero scalar multiples
  have the same wave front set, and complex conjugation reflects the frequencies.
* `Distribution.isMicrolocallySmoothAt_neg_iff_of_mapCLM_conj_eq`: a real distribution is
  microlocally smooth at `(x, -ξ)` exactly when it is at `(x, ξ)`.
* `Distribution.localFourier_eq_fourier`: where `T` is a locally integrable function `f`, the
  localized Fourier transform is the Fourier transform of `φ f`.
* `Distribution.isMicrolocallySmoothAt_of_apply_eq_integral`: there is no wave front set over an
  open set on which `T` is a smooth function; in particular
  `Distribution.waveFrontSet_ofFun_eq_empty` for a function smooth on `Ω`.
* `Distribution.waveFrontSet_delta`: the point mass at `x₀ ∈ Ω` has wave front set
  `{x₀} × (E \ {0})`.
* `Distribution.waveFrontSet_ofFun_one_map_subtype`: the surface measure of a subspace `V`, that
  is, Lebesgue measure of `V` pushed forward to `E`, has wave front set `(Ω ∩ V) × (Vᗮ \ {0})`,
  the conormal set of `V`. Its localized Fourier transform is computed by
  `Distribution.localFourier_ofFun_one_map_subtype` as a Fourier transform on `V`.
* `Distribution.waveFrontSet_ofFun_one_map_of_injective`: an additive Haar measure pushed forward
  along an injective linear map `L` has wave front set the conormal set of `range L`. By uniqueness
  of Haar measure it is a positive multiple of the surface measure of `range L`; this is how a
  measure on a submanifold reads in charts in which the submanifold is a linear subspace.
* `Distribution.waveFrontSet_transportCLM`: the wave front set is invariant under linear changes
  of coordinates, with covectors transforming by the transpose. If a linear isomorphism
  `e : E' ≃L[ℝ] E` between possibly different spaces identifies `Ω'` with `Ω`, then `(x, ξ)` lies
  in the wave front set of the transport `e^* T = φ ↦ T (φ ∘ e⁻¹)` exactly when
  `(e x, (e⁻¹)ᵀ ξ)` lies in that of `T`. The underlying identity
  `Distribution.localFourier_transportCLM` moves localized Fourier transforms. For a linear
  isometry `L`, `(L⁻¹)ᵀ = L`; a typical use is the swap of the factors of a Euclidean product.
* `Distribution.waveFrontSet_compCLMOfContinuousLinearEquiv`: the same for the pullback along a
  linear automorphism of `E`, a nonzero multiple of the transport; its localized Fourier
  transforms are rescaled by `|det e|⁻¹`
  (`Distribution.localFourier_compCLMOfContinuousLinearEquiv`).

## Implementation notes

The cutoffs `φ` are complex test functions, as in Hörmander's definition. Rapid decay on a set
`Γ` means a bound `(1 + ‖η‖) ^ N * ‖localFourier T φ η‖ ≤ C` on `Γ` for every `N`, and an open
cone is an open set closed under multiplication by positive reals. The complex conjugate of `T`
is `mapCLM conjCLE T`, and the complex point mass at `x₀` is `mapCLM ofRealCLM (delta x₀)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §8.1,
  Definition 8.1.2, and §8.2, Theorem 8.2.4 (the wave front set of a pullback, here along a
  linear change of coordinates).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- The **localized Fourier transform** `η ↦ T (φ e_η)` of a complex distribution `T` on `Ω`, cut
off by a complex test function `φ`, where `e_η x = 𝐞 (-⟪x, η⟫)`. It is the Fourier transform of
the compactly supported distribution `φ T`. -/
def localFourier (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) : ℂ :=
  T.complexPairing
    (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ)

/-- The defining equation of `Distribution.localFourier`: `T` paired with the product of `φ` and
the Fourier atom `e_η`. -/
theorem localFourier_def (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    T.localFourier φ η = T.complexPairing
      (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ) := by
  rw [localFourier]

/-- The localized Fourier transform at `η` pairs `T` with any test function equal to
`x ↦ φ x * 𝐞 (-⟪x, η⟫)`. -/
theorem localFourier_eq (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {η : E} {ψ : 𝓓(Ω, ℂ)}
    (hψ : ∀ x, ψ x = φ x * 𝐞 (-⟪x, η⟫)) : T.localFourier φ η = T.complexPairing ψ := by
  rw [localFourier]
  congr 1
  ext x
  simp [hψ, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply]

/-- The localized Fourier transform is additive in the distribution. -/
@[simp]
theorem localFourier_add (T S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (T + S).localFourier φ η = T.localFourier φ η + S.localFourier φ η :=
  complexPairing_add T S _

/-- The localized Fourier transform is complex-linear in the distribution. -/
@[simp]
theorem localFourier_smul (c : ℂ) (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (c • T).localFourier φ η = c * T.localFourier φ η :=
  complexPairing_smul c T _

/-- At the zero frequency the localized Fourier transform is the pairing `T φ` with the cutoff. -/
@[simp]
theorem localFourier_at_zero (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    T.localFourier φ 0 = T.complexPairing φ :=
  localFourier_eq T φ fun x ↦ by simp

/-- Modulating a cutoff by Fourier atoms `η ↦ φ e_η` depends continuously on the frequency. -/
private theorem continuous_bilinLeftCLM_fourierAtom (φ : 𝓓(Ω, ℂ)) :
    Continuous fun η : E ↦
      bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ := by
  refine continuous_of_contDiff_uncurry
    φ.hasCompactSupport.isCompact φ.tsupport_subset (fun η ↦ ?_) ?_
  · simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
    exact tsupport_mul_subset_left
  · simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
    exact (φ.contDiff.comp contDiff_snd).mul TauCeti.contDiff_uncurry_fourierAtom

/-- The localized Fourier transform `η ↦ T (φ e_η)` is continuous in the frequency. -/
theorem continuous_localFourier (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    Continuous (T.localFourier φ) :=
  T.complexPairing.continuous.comp (continuous_bilinLeftCLM_fourierAtom φ)

/-- If `S` pairs with each complex test function `ψ` as `T` with `P ψ`, where `P` acts as
multiplication by `g`, then the localized Fourier transform of `S` with cutoff `φ` is that of `T`
with cutoff `P φ`: multiplication by `g` commutes with modulation by the Fourier atom. -/
theorem localFourier_eq_of_complexPairing_eq {S T : 𝓓'(Ω, ℂ)} {P : 𝓓(Ω, ℂ) → 𝓓(Ω, ℂ)}
    {g : E → ℝ} (hS : ∀ ψ, S.complexPairing ψ = T.complexPairing (P ψ))
    (hP : ∀ ψ x, P ψ x = g x • ψ x) (φ : 𝓓(Ω, ℂ)) (η : E) :
    S.localFourier φ η = T.localFourier (P φ) η := by
  rw [localFourier, localFourier, hS]
  congr 1
  ext x
  simp [bilinLeftCLM_apply, hP, mul_assoc]

/-- The localized Fourier transform of a smooth multiple `g T` with cutoff `φ` is that of `T` with
cutoff `g φ`. -/
@[simp]
theorem localFourier_smulLeftCLM (T : 𝓓'(Ω, ℂ)) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (φ : 𝓓(Ω, ℂ)) (η : E) :
    (smulLeftCLM Ω ℂ ⊤ g T).localFourier φ η =
      T.localFourier (TestFunction.smulLeftCLM Ω ℂ ⊤ g φ) η :=
  localFourier_eq_of_complexPairing_eq (complexPairing_smulLeftCLM hg T)
    (TestFunction.smulLeftCLM_apply_apply hg) φ η

/-- The localized Fourier transform of a multiple `g T`, for `g` smooth on `Ω` only, with cutoff
`φ` is that of `T` with cutoff `g φ`. -/
@[simp]
theorem localFourier_smulLeftCLMOfContDiffOn [FiniteDimensional ℝ E] (T : 𝓓'(Ω, ℂ)) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (smulLeftCLMOfContDiffOn hg T).localFourier φ η =
      T.localFourier (TestFunction.smulLeftCLMOfContDiffOn hg φ) η :=
  localFourier_eq_of_complexPairing_eq (complexPairing_smulLeftCLMOfContDiffOn hg T)
    (TestFunction.smulLeftCLMOfContDiffOn_apply hg) φ η

/-- The localized Fourier transform of a restriction `T|_{Ω'}` with cutoff `φ` is that of `T`
with cutoff `φ` extended by zero. -/
@[simp]
theorem localFourier_restrictCLM {Ω' : Opens E} (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω', ℂ)) (η : E) :
    (restrictCLM T : 𝓓'(Ω', ℂ)).localFourier φ η =
      T.localFourier (TestFunction.monoCLM ℝ φ) η := by
  rw [localFourier, localFourier, complexPairing_restrictCLM]
  congr 1
  ext x
  by_cases h : Ω' ≤ Ω <;> simp [h, bilinLeftCLM_apply]

/-- A complex distribution `T` is **microlocally smooth** at `(x, ξ)` if some complex test
function `φ` with `φ x ≠ 0` has localized Fourier transform `localFourier T φ` rapidly
decreasing in an open cone `Γ` containing `ξ`. -/
def IsMicrolocallySmoothAt (T : 𝓓'(Ω, ℂ)) (x ξ : E) : Prop :=
  ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
    (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
    ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C

/-- Unfolds `IsMicrolocallySmoothAt` into its cutoff, cone and decay witnesses. -/
theorem isMicrolocallySmoothAt_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} :
    T.IsMicrolocallySmoothAt x ξ ↔
      ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
        ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C :=
  Iff.rfl

/-- The **wave front set** of a complex distribution `T` on `Ω`: the pairs `(x, ξ)` with `x ∈ Ω`
and `ξ ≠ 0` at which `T` is not microlocally smooth. -/
def waveFrontSet (T : 𝓓'(Ω, ℂ)) : Set (E × E) :=
  {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧ ¬ T.IsMicrolocallySmoothAt p.1 p.2}

@[simp]
theorem mem_waveFrontSet_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} :
    (x, ξ) ∈ T.waveFrontSet ↔ x ∈ Ω ∧ ξ ≠ 0 ∧ ¬ T.IsMicrolocallySmoothAt x ξ :=
  Iff.rfl

/-- Microlocal smoothness depends only on the ray through the frequency. -/
theorem isMicrolocallySmoothAt_smul_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} {t : ℝ} (ht : 0 < t) :
    T.IsMicrolocallySmoothAt x (t • ξ) ↔ T.IsMicrolocallySmoothAt x ξ := by
  -- An open cone contains `ξ` exactly when it contains `t • ξ`.
  have key {s : ℝ} (hs : 0 < s) {ζ : E} :
      T.IsMicrolocallySmoothAt x ζ → T.IsMicrolocallySmoothAt x (s • ζ) := by
    rintro ⟨φ, hφ, Γ, hΓ, hζ, hcone, hdecay⟩
    exact ⟨φ, hφ, Γ, hΓ, hcone s hs ζ hζ, hcone, hdecay⟩
  refine ⟨fun h => ?_, key ht⟩
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using key (inv_pos.2 ht) h

/-- The set of points at which a distribution is microlocally smooth is open. -/
theorem isOpen_setOf_isMicrolocallySmoothAt (T : 𝓓'(Ω, ℂ)) :
    IsOpen {p : E × E | T.IsMicrolocallySmoothAt p.1 p.2} := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨φ, hφ, Γ, hΓ, hξ, hcone, hdecay⟩ => ?_
  have hU : IsOpen {y : E | φ y ≠ 0} := isOpen_ne_fun φ.continuous continuous_const
  filter_upwards [(hU.prod hΓ).mem_nhds ⟨hφ, hξ⟩] with q hq
  exact ⟨φ, hq.1, Γ, hΓ, hq.2, hcone, hdecay⟩

/-! ### Scalar multiples and conjugation -/

/-- A scalar multiple of `T` is microlocally smooth wherever `T` is. -/
theorem IsMicrolocallySmoothAt.smul {T : 𝓓'(Ω, ℂ)} {x ξ : E} (h : T.IsMicrolocallySmoothAt x ξ)
    (c : ℂ) : (c • T).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφ, Γ, hΓ, hξ, hcone, hdecay⟩ := h
  refine ⟨φ, hφ, Γ, hΓ, hξ, hcone, fun N => ?_⟩
  obtain ⟨C, hC⟩ := hdecay N
  refine ⟨‖c‖ * C, fun η hη => ?_⟩
  rw [localFourier_smul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC η hη) (norm_nonneg c)

/-! ### Support, smooth functions and point masses -/

/-- A distribution whose localized Fourier transform, for a cutoff not vanishing at `x`, decays
rapidly on all of `E` is microlocally smooth at `x` in every direction. -/
theorem isMicrolocallySmoothAt_of_forall_decay {T : 𝓓'(Ω, ℂ)} {x : E} {φ : 𝓓(Ω, ℂ)}
    (hφ : φ x ≠ 0) (h : ∀ N : ℕ, ∃ C, ∀ η, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C) (ξ : E) :
    T.IsMicrolocallySmoothAt x ξ :=
  ⟨φ, hφ, univ, isOpen_univ, mem_univ ξ, fun _ _ _ _ => mem_univ _,
    fun N => (h N).imp fun _ hC η _ => hC η⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The localized Fourier transform vanishes for a cutoff whose support is disjoint from the
support of the distribution. -/
theorem localFourier_eq_zero_of_disjoint_dsupport {T : 𝓓'(Ω, ℂ)} {φ : 𝓓(Ω, ℂ)}
    (h : Disjoint (tsupport φ) (dsupport T)) (η : E) : T.localFourier φ η = 0 := by
  rw [localFourier, ← map_zero T.complexPairing]
  -- The cut-off test function vanishes on the open neighbourhood `(tsupport φ)ᶜ` of the support.
  refine complexPairing_eq_of_eventuallyEq T ?_
  refine eventuallyEq_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhdsSet.2
    h.subset_compl_left) fun y hy => ?_
  simp [image_eq_zero_of_notMem_tsupport hy]

/-- A distribution is microlocally smooth in every direction at a point of `Ω` outside its
support. -/
theorem isMicrolocallySmoothAt_of_notMem_dsupport {T : 𝓓'(Ω, ℂ)} {x : E} (hx : x ∈ Ω)
    (hxT : x ∉ dsupport T) (ξ : E) : T.IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
    (isClosed_dsupport.isOpen_compl.mem_nhds hxT) hx (1 : ℂ)
  refine isMicrolocallySmoothAt_of_forall_decay (φ := φ) (by simp [hφx])
    (fun N => ⟨0, fun η => ?_⟩) ξ
  simp [localFourier_eq_zero_of_disjoint_dsupport
    (disjoint_left.2 fun _ hy => hφ hy : Disjoint (tsupport φ) (dsupport T)) η]

/-- The zero distribution is microlocally smooth in every direction at every point of `Ω`. -/
theorem isMicrolocallySmoothAt_zero {x : E} (hx : x ∈ Ω) (ξ : E) :
    (0 : 𝓓'(Ω, ℂ)).IsMicrolocallySmoothAt x ξ :=
  isMicrolocallySmoothAt_of_notMem_dsupport hx (by simp) ξ

/-- The wave front set lies over the support of the distribution. -/
theorem waveFrontSet_subset_dsupport (T : 𝓓'(Ω, ℂ)) :
    T.waveFrontSet ⊆ dsupport T ×ˢ univ := by
  rintro ⟨x, ξ⟩ ⟨hx, -, hT⟩
  exact ⟨by_contra fun hxT => hT (isMicrolocallySmoothAt_of_notMem_dsupport hx hxT ξ), trivial⟩

/-- The zero distribution has empty wave front set. -/
@[simp]
theorem waveFrontSet_zero : (0 : 𝓓'(Ω, ℂ)).waveFrontSet = ∅ := by
  have h : dsupport ⇑(0 : 𝓓'(Ω, ℂ)) = ∅ := (dsupport_eq_empty_iff _).2 rfl
  refine subset_empty_iff.1 ((waveFrontSet_subset_dsupport 0).trans ?_)
  rw [h, empty_prod]

variable [MeasurableSpace E] [BorelSpace E]

/-- If `T` coincides on a set `U` with a locally integrable function `f`, in the sense that
`T φ = ∫ φ • f` for every real test function `φ` supported in `U`, then for a cutoff `φ` supported
in `U` the localized Fourier transform of `T` is the Fourier transform of `φ f`. -/
theorem localFourier_eq_fourier {T : 𝓓'(Ω, ℂ)} {U : Set E} {f : E → ℂ}
    (hf : MeasureTheory.LocallyIntegrableOn f U)
    (hT : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y) {φ : 𝓓(Ω, ℂ)}
    (hφ : tsupport φ ⊆ U) (η : E) : T.localFourier φ η = 𝓕 (fun y => φ y * f y) η := by
  have hψ : tsupport (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
      (TauCeti.contDiff_fourierAtom η) φ) ⊆ U := by
    rw [bilinLeftCLM_apply]
    exact (tsupport_mul_subset_left (f := φ)).trans hφ
  rw [localFourier, complexPairing_eq_integral hf hT hψ, Real.fourier_eq]
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', Circle.smul_def, smul_eq_mul,
    TauCeti.fourierAtom_eq_fourierChar]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- **Microlocal smoothness over the smooth part.** If `T` coincides on an open set `U` with a
function `f` smooth on `U`, in the sense that `T φ = ∫ φ • f` for every real test function `φ`
supported in `U`, then `T` is microlocally smooth at every point of `U ∩ Ω` in every direction. -/
theorem isMicrolocallySmoothAt_of_apply_eq_integral {T : 𝓓'(Ω, ℂ)} {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hT : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y) {x : E} (hxU : x ∈ U)
    (hxΩ : x ∈ Ω) (ξ : E) : T.IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφU, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
    (hU.mem_nhds hxU) hxΩ (1 : ℂ)
  -- The product `φ f` is smooth and compactly supported, so its Fourier transform decays rapidly.
  have hg : ContDiff ℝ ∞ fun y => φ y * f y := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · exact φ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hφU h)] with z hz
      simp [hz]
  refine isMicrolocallySmoothAt_of_forall_decay (φ := φ) (by simp [hφx]) (fun N => ?_) ξ
  simpa only [localFourier_eq_fourier (hf.continuousOn.locallyIntegrableOn hU.measurableSet) hT
    hφU] using TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hg
      φ.hasCompactSupport.mul_right N

/-! ### The surface measure of a subspace -/

/-! ### Haar measure on the image of an injective linear map -/

section LinearImage

open MeasureTheory
open scoped NNReal

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

end LinearImage

end FiniteDimensional

/-! ### Linear changes of coordinates -/

section LinearEquiv

open scoped InnerProduct

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E]
  [CompleteSpace E'] {Ω' : Opens E'}

end Transport

variable {V : Opens E}

variable [FiniteDimensional ℝ E]

end LinearEquiv

end Distribution
