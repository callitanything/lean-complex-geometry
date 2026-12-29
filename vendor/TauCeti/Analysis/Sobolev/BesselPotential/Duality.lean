/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/Duality.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexOrder
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Uniform.Space
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The density pairing of the Bessel-potential spaces `H^{s,p}` and `H^{-s,q}`

Let `E` be a finite-dimensional real inner product space, `1 / p + 1 / q = 1`, and let
`B : F →L[ℂ] G →L[ℂ] K` be a continuous bilinear map, for instance the evaluation pairing of a
fiber `F` with its dual. Writing `J^s = 𝓕⁻ (⟨ξ⟩ ^ s 𝓕 ·)` for the Bessel potential, an element `u`
of Mathlib's Bessel-potential space `H^{s,p}(E, F)` is a tempered distribution with
`J^s u ∈ Lᵖ`, and `J^s u` is its `Lᵖ` part `u.toLp`. The **density pairing**

`⟨u, w⟩ = ∫ B ((J^s u) x) ((J^{-s} w) x) dx`,  `u ∈ H^{s,p}(E, F)`, `w ∈ H^{-s,q}(E, G)`,

pairs the `Lᵖ` and `L^q` parts by Hölder's inequality, with reciprocal Fourier weights
`⟨ξ⟩ ^ s` and `⟨ξ⟩ ^ (-s)`. It is the continuous extension of `∫ B (φ x) (ψ x) dx` from Schwartz
functions: the transpose of a Fourier multiplier for the bilinear pairing has the reflected
symbol (`SchwartzMap.integral_bilin_fourierMultiplierCLM_eq`), the Bessel potentials have the even
symbol `⟨ξ⟩ ^ s`, so they are symmetric, and `J^s` and `J^{-s}` cancel. For scalar test functions
it is the distributional action `u ψ` of `u`.

For `1 ≤ p < ∞` and a complex Hilbert space `F`, the pairing of `H^{s,p}(E, F)` with
`H^{-s,q}(E, F⋆)`, `F⋆ = StrongDual ℂ F`, identifies `H^{-s,q}(E, F⋆)` isometrically with the
continuous dual of `H^{s,p}(E, F)`. This is the duality between positive and negative order Sobolev
spaces used to extend operators to distributions by transposition. The pairing is bilinear, not
sesquilinear: no complex conjugation is involved, and the identification is complex-linear. The
Bessel potentials `J^s : H^{s,p} → Lᵖ` and `J^{-s} : H^{-s,q} → L^q` are isometric isomorphisms,
which reduce the statement to the duality `L^q(E, F⋆) ≃ (Lᵖ(E, F))⋆` of Lebesgue–Bochner spaces
with values in a Hilbert space: the Bochner integral pairing is isometric
(`TauCeti.norm_bochnerDualMap`) and onto (`TauCeti.bochnerDualMap_surjective`).

The sesquilinear counterpart is the `L²` inner product: for Schwartz functions `a` and `b` with
values in a complex Hilbert space, the inner product of the `L²` parts of `a ∈ H^{-r}` and
`b ∈ H^r` is `∫ ⟪a, b⟫`, so `|∫ ⟪a, b⟫| ≤ ‖a‖_{H^{-r}} ‖b‖_{H^r}`.

## Main declarations

* `ContinuousLinearMap.besselPotentialPairing B s p q`: the density pairing
  `H^{s,p}(E, F) × H^{-s,q}(E, G) → K` induced by `B`, as a continuous bilinear map.
* `ContinuousLinearMap.besselPotentialPairing_apply`: its integral formula.
* `ContinuousLinearMap.norm_besselPotentialPairing_le`: `‖⟨u, w⟩‖ ≤ ‖B‖ ‖u‖ ‖w‖`.
* `ContinuousLinearMap.besselPotentialPairing_toBesselPotentialSpaceCLM`: on Schwartz functions
  the pairing is `∫ B (φ x) (ψ x) dx`, and
  `ContinuousLinearMap.eq_besselPotentialPairing_of_forall`: for `p, q < ∞` it is the only
  continuous bilinear map with this property.
* `BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing`: the distribution `u` acts on a
  scalar Schwartz function `ψ` by `u ψ = ⟨u, ψ⟩`, and
  `BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing_left` is the same with `ψ` in the
  first slot.
* `BesselPotentialSpace.norm_toDistr_apply_le`: hence `‖u ψ‖ ≤ ‖u‖_{H^{s,p}} ‖ψ‖_{H^{-s,q}}`.
* `BesselPotentialSpace.dualEquiv`: the isometric isomorphism
  `H^{-s,q}(E, F⋆) ≃ₗᵢ[ℂ] (H^{s,p}(E, F))⋆` given by the density pairing, for `1 ≤ p < ∞`, with
  `BesselPotentialSpace.dualEquiv_apply_eq_integral` and its Schwartz-function form
  `BesselPotentialSpace.dualEquiv_toBesselPotentialSpaceCLM`.
* `TemperedDistribution.memSobolev_neg_of_norm_le`: a scalar tempered distribution `u` with
  `‖u φ‖ ≤ C ‖φ‖_{H^{t,p}}` for all Schwartz functions `φ` lies in `H^{-t,q}`.
* `SchwartzMap.inner_toLp_toBesselPotentialSpaceCLM_neg`,
  `SchwartzMap.norm_integral_inner_le_norm_toBesselPotentialSpaceCLM_mul_norm`: the `L²` pairing
  of `H^{-r}` and `H^r` on Schwartz functions, and `|∫ ⟪a, b⟫| ≤ ‖a‖_{H^{-r}} ‖b‖_{H^r}`.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_neg_le_of_forall`: conversely, a bound
  `|∫ ⟪a, v⟫| ≤ C ‖v‖_{H^r}` for all Schwartz `v` gives `‖a‖_{H^{-r}} ≤ C`; together
  (`SchwartzMap.norm_toBesselPotentialSpaceCLM_neg_le_iff`), the `H^{-r}` norm is the dual norm of
  the `H^r` norm for the `L²` pairing.
* `SchwartzMap.inner_toLp_besselPotentialCLM_left`: the Bessel potentials `J^a` of real order are
  symmetric for the `L²` inner product of Schwartz functions.
* `BesselPotentialSpace.eq_zero_of_forall_inner_toLp_eq_zero`: an element of `H^r` whose `L²` part
  is orthogonal to the `L²` parts of all Schwartz functions in `H^{-r}` is zero.
* `BesselPotentialSpace.inner_inclusion_toBesselPotentialSpaceCLM`,
  `BesselPotentialSpace.norm_inner_inclusion_le`: for `m ≤ r`, the `H^m` inner product of
  `Y ∈ H^r` with a Schwartz function `φ` is `⟪Y, J^{2 (m - r)} φ⟫_{H^r}`, hence bounded by
  `‖φ‖_{H^{2m - r}} ‖Y‖_{H^r}`.
* `BesselPotentialSpace.exists_inclusion_eq_and_norm_le`: conversely, an element of `H^m` whose
  `H^m` inner products with Schwartz functions `φ` are bounded by `M ‖φ‖_{H^{2m - r}}` lies in
  `H^r`, with norm at most `M`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999,
  §9.3 (the dual of `H_s` is `H_{-s}` under the extension of the bilinear pairing of Schwartz
  functions).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §1.
* J. Bergh, J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, §6.2 (the dual
  of `H^{s,p}` is `H^{-s,q}`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

namespace ContinuousLinearMap

variable [CompleteSpace F] [CompleteSpace G] [CompleteSpace K]

/-- The **density pairing** `⟨u, w⟩ = ∫ B ((J^s u) x) ((J^{-s} w) x) dx` of the Bessel-potential
spaces `H^{s,p}(E, F)` and `H^{-s,q}(E, G)` for Hölder conjugate `p` and `q`, induced by a
continuous bilinear map `B`. It pairs the `Lᵖ` and `L^q` parts of `u` and `w` by Mathlib's
`ContinuousLinearMap.lpPairing`, and extends `∫ B (φ x) (ψ x) dx` from Schwartz functions
(`ContinuousLinearMap.besselPotentialPairing_toBesselPotentialSpaceCLM`). -/
def besselPotentialPairing (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] :
    H^{s, p}(E, F) →L[ℂ] H^{-s, q}(E, G) →L[ℂ] K :=
  (B.lpPairing volume p q).bilinearComp
    (BesselPotentialSpace.toLpₗᵢ E F s p).toLinearIsometry.toContinuousLinearMap
    (BesselPotentialSpace.toLpₗᵢ E G (-s) q).toLinearIsometry.toContinuousLinearMap

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The density pairing is the integral of `B` applied to the `Lᵖ` and `L^q` parts. -/
theorem besselPotentialPairing_apply (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ) (u : H^{s, p}(E, F))
    (w : H^{-s, q}(E, G)) :
    B.besselPotentialPairing s p q u w = ∫ x, B (u.toLp x) (w.toLp x) := by
  simp [besselPotentialPairing, lpPairing_eq_integral]

/-- Hölder's inequality for the density pairing: `‖⟨u, w⟩‖ ≤ ‖B‖ ‖u‖_{H^{s,p}} ‖w‖_{H^{-s,q}}`. -/
theorem norm_besselPotentialPairing_le (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ) (u : H^{s, p}(E, F))
    (w : H^{-s, q}(E, G)) :
    ‖B.besselPotentialPairing s p q u w‖ ≤ ‖B‖ * ‖u‖ * ‖w‖ := by
  rw [besselPotentialPairing_apply, ← BesselPotentialSpace.norm_toLp_eq u,
    ← BesselPotentialSpace.norm_toLp_eq w]
  calc ‖∫ x, B (u.toLp x) (w.toLp x)‖ ≤ ∫ x, ‖B (u.toLp x) (w.toLp x)‖ :=
        norm_integral_le_integral_norm _
    _ = ‖B.holder 1 u.toLp w.toLp‖ := by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae ((B.coeFn_holder (r := 1) u.toLp w.toLp).mono fun x hx ↦ by
          simp only [hx])
    _ ≤ ‖B‖ * ‖u.toLp‖ * ‖w.toLp‖ := B.norm_holder_apply_apply_le _ _

end ContinuousLinearMap

namespace BesselPotentialSpace

section Distribution

variable [CompleteSpace F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

variable (q) in
/-- The distribution underlying `u ∈ H^{s,p}(E, F)` acts on a scalar Schwartz function `ψ`, viewed
in `H^{-s,q}(E)`, by the density pairing with the scalar multiplication `(v, c) ↦ c • v`. -/
theorem toDistr_apply_eq_besselPotentialPairing {s : ℝ} (u : H^{s, p}(E, F)) (ψ : 𝓢(E, ℂ)) :
    u.toDistr ψ = (ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing s p q u
      (SchwartzMap.toBesselPotentialSpaceCLM (-s) q ψ) := by
  rw [ContinuousLinearMap.besselPotentialPairing_apply, ← besselPotential_neg_toLp_eq (f := u),
    TemperedDistribution.besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_eq (by fun_prop)]
  simp only [norm_neg]
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := -s) (p := q) ψ] with x hx
  rw [hx]
  simp

variable (q) in
/-- The distribution underlying `u ∈ H^{s,p}(E, F)` is bounded on scalar Schwartz functions by the
dual norm: `‖u ψ‖ ≤ ‖u‖_{H^{s,p}} ‖ψ‖_{H^{-s,q}}`. -/
theorem norm_toDistr_apply_le {s : ℝ} (u : H^{s, p}(E, F)) (ψ : 𝓢(E, ℂ)) :
    ‖u.toDistr ψ‖ ≤ ‖u‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) q ψ‖ := by
  rw [toDistr_apply_eq_besselPotentialPairing q]
  refine (ContinuousLinearMap.norm_besselPotentialPairing_le _ s u _).trans ?_
  rw [mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact ContinuousLinearMap.opNorm_lsmul_le

end Distribution

section Dual

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

end Dual

end BesselPotentialSpace

namespace TemperedDistribution

end TemperedDistribution

namespace SchwartzMap

section L2Pairing

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end L2Pairing

end SchwartzMap

namespace BesselPotentialSpace

section Inclusion

open SchwartzMap
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end Inclusion

end BesselPotentialSpace
