/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/WaveFrontSet/Sobolev/VectorValued.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
public import TauCeti.Analysis.Distribution.WaveFrontSet.VectorValued
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Sobolev wave front set of a vector-valued distribution

Let `F` be a complex normed space and `T : 𝓓'(Ω, F)` a distribution with values in `F`. Each
complex-linear functional `ℓ : F →L[ℂ] ℂ` gives a complex component `ℓ ∘ T : 𝓓'(Ω, ℂ)`. As for the
wave front set (`Distribution.vectorWaveFrontSet`), the **`H^s` wave front set** of `T`
(`Distribution.vectorSobolevWaveFrontSet s T`) is the union of the `H^s` wave front sets of these
components, and the **`H^s` singular support** of `T`
(`Distribution.vectorSobolevSingularSupport s T`) is the union of their `H^s` singular supports:
the points near which some component is not `H^s`.

When `F` is finite dimensional and `(bᵢ)` is a basis of `F` (a frame), every component is a linear
combination of the frame components `bᵢ* ∘ T`, so both sets are the unions over the frame
components alone, for any frame (`Distribution.vectorSobolevWaveFrontSet_eq_iUnion_basis`,
`Distribution.vectorSobolevSingularSupport_eq_iUnion_basis`). This is the notion of local Sobolev
regularity of distributions with values in a vector bundle, where `T` is localized in a chart and
trivialized by a frame; the results here show that it does not depend on the frame. A smooth change
of frame `G = ∑ᵢ gᵢ Aᵢ : E → (F →L[ℂ] F')` does not enlarge either set
(`Distribution.vectorSobolevWaveFrontSet_sum_mapCLM_smulLeftCLM_subset`,
`Distribution.vectorSobolevSingularSupport_sum_mapCLM_smulLeftCLM_subset`).

For finite-dimensional `F` a single cutoff witnesses the regularity of all components at once. A
point `x ∈ Ω` lies outside the `H^s` singular support of `T` exactly when some test function `φ`
with `φ x ≠ 0` makes `η ↦ ⟨η⟩ ^ s (ℓ ∘ T) (φ e_η)` square integrable for every `ℓ`, that is,
`φ T ∈ H^s` componentwise (`Distribution.notMem_vectorSobolevSingularSupport_iff`); the microlocal
counterpart, with one cutoff and one cone, is `Distribution.notMem_vectorSobolevWaveFrontSet_iff`.
Consequently both sets are relatively closed (`Distribution.isOpen_diff_vectorSobolevWaveFrontSet`,
`Distribution.isOpen_diff_vectorSobolevSingularSupport`), and every vector-valued distribution has a
finite Sobolev order near every compact set
(`Distribution.exists_disjoint_vectorSobolevSingularSupport`).

## Main declarations

* `Distribution.vectorSobolevWaveFrontSet s T`: the `H^s` wave front set of an `F`-valued
  distribution.
* `Distribution.vectorSobolevSingularSupport s T`: its `H^s` singular support, the projection of
  the `H^s` wave front set (`Distribution.fst_image_vectorSobolevWaveFrontSet`).
* `Distribution.vectorSobolevWaveFrontSet_eq_sobolevWaveFrontSet`,
  `Distribution.vectorSobolevSingularSupport_eq_sobolevSingularSupport`: for `F = ℂ` they are the
  `H^s` wave front set and the `H^s` singular support of `T`.
* `Distribution.vectorSobolevWaveFrontSet_eq_iUnion_basis`,
  `Distribution.vectorSobolevSingularSupport_eq_iUnion_basis`,
  `Distribution.notMem_vectorSobolevSingularSupport_iff_forall_basis`: independence of the frame.
* `Distribution.notMem_vectorSobolevWaveFrontSet_iff`,
  `Distribution.notMem_vectorSobolevSingularSupport_iff`: one cutoff serves all components.
* `Distribution.exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet`: a conic
  neighbourhood of a covector outside the `H^s` wave front set lies outside it.
* `Distribution.exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet_span`: if `(x, ±ξ)` are
  outside the `H^s` wave front set, so is `U × Γ` for an open cone `Γ` containing the nonzero
  multiples of `ξ`.
* `Distribution.notMem_vectorSobolevWaveFrontSet_of_forall_re_inner`,
  `Distribution.isMicrolocallySobolevAt_re_inner_of_notMem_vectorSobolevWaveFrontSet`: for values
  in a complex inner product space, `(x, ±ξ)`, with `x ∈ Ω` and `ξ ≠ 0`, lie outside the `H^s` wave
  front set exactly when the real parts `Re ⟪w, T⟫` of all components are microlocally `H^s` at
  `(x, ±ξ)`.
* `Distribution.vectorSobolevWaveFrontSet_eq_empty_iff`: the `H^s` wave front set is empty exactly
  when that of every component is.
* `Distribution.vectorSobolevWaveFrontSet_sum_mapCLM_smulLeftCLM_subset`,
  `Distribution.vectorSobolevSingularSupport_sum_mapCLM_smulLeftCLM_subset`: smooth changes of
  frame.
* `Distribution.exists_disjoint_vectorSobolevSingularSupport`: the local finite Sobolev order.
* `Distribution.vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet`: inclusions of
  `H^s` wave front sets with a fixed order shift, on an open set, give the inclusion of wave front
  sets there.
* `Distribution.vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta_eq_empty`,
  `Distribution.vectorSobolevSingularSupport_mapCLM_toSpanSingleton_delta_eq_empty`: in dimension
  `d`, the point mass `δ_{x₀} v` is `H^s` for `s < -d / 2`.
* `Distribution.vectorSobolevWaveFrontSet_mapCLM_toSpanSingleton_delta`,
  `Distribution.vectorSobolevSingularSupport_mapCLM_toSpanSingleton_delta`: in dimension `d > 0`,
  the point mass `δ_{x₀} v` at `x₀ ∈ Ω` with `v ≠ 0` is not `H^s` at `x₀` for `s ≥ -d / 2`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.1 (the wave front set of a vector-valued distribution as the union over its
  components).
* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Complex Filter Module Set TopologicalSpace TestFunction MeasureTheory
open scoped Distributions Topology ContDiff InnerProduct

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-! ### The `H^s` wave front set -/

/-- The **`H^s` wave front set** of a distribution `T` with values in a complex normed space `F`:
the union of the `H^s` wave front sets of its complex components `ℓ ∘ T`, for `ℓ : F →L[ℂ] ℂ`. -/
def vectorSobolevWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, F)) : Set (E × E) :=
  ⋃ ℓ : F →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s

/-- The `H^s` wave front set of each component lies in the `H^s` wave front set. -/
theorem sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet (s : ℝ) (ℓ : F →L[ℂ] ℂ)
    (T : 𝓓'(Ω, F)) :
    (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s ⊆ T.vectorSobolevWaveFrontSet s :=
  subset_iUnion (fun ℓ : F →L[ℂ] ℂ ↦ (mapCLM (ℓ.restrictScalars ℝ) T).sobolevWaveFrontSet s) ℓ

/-! #### Linear maps of the values and scalar multiples -/

/-! #### Sums -/

/-! #### Smooth multiples, restriction and linear changes of coordinates -/

section SmulLeft

variable {g : E → ℝ}

end SmulLeft

section Restriction

variable {Ω' : Opens E}

end Restriction

section LinearEquiv

variable {V : Opens E}

end LinearEquiv

/-! ### Values in an inner product space -/

section InnerProductValues

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

end InnerProductValues

/-! ### The `H^s` singular support -/

/-- The **`H^s` singular support** of a distribution `T` with values in a complex normed space `F`:
the union of the `H^s` singular supports of its complex components `ℓ ∘ T`, for `ℓ : F →L[ℂ] ℂ`,
that is, the points of `Ω` near which some component of `T` is not `H^s`. -/
def vectorSobolevSingularSupport (s : ℝ) (T : 𝓓'(Ω, F)) : Set E :=
  ⋃ ℓ : F →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).sobolevSingularSupport s

/-- **The projection of the `H^s` wave front set is the `H^s` singular support.** -/
theorem fst_image_vectorSobolevWaveFrontSet (s : ℝ) (T : 𝓓'(Ω, F)) :
    Prod.fst '' T.vectorSobolevWaveFrontSet s = T.vectorSobolevSingularSupport s := by
  simp only [vectorSobolevWaveFrontSet, vectorSobolevSingularSupport, image_iUnion,
    fst_image_sobolevWaveFrontSet]

/-! ### Frames -/

section Frame

variable [FiniteDimensional ℂ F] {ι : Type*}

/-- **Independence of the frame.** For every basis `b` of `F`, the `H^s` wave front set of `T` is
the union of the `H^s` wave front sets of the frame components `bᵢ* ∘ T`. -/
theorem vectorSobolevWaveFrontSet_eq_iUnion_basis (s : ℝ) (b : Module.Basis ι ℂ F)
    (T : 𝓓'(Ω, F)) :
    T.vectorSobolevWaveFrontSet s =
      ⋃ i, (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).sobolevWaveFrontSet
        s := by
  have := FiniteDimensional.fintypeBasisIndex b
  refine (iUnion_subset fun ℓ ↦ ?_).antisymm
    (iUnion_subset fun i ↦ sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s _ T)
  rw [mapCLM_eq_sum_basis b]
  exact (sobolevWaveFrontSet_sum_subset s _ _).trans <| iUnion₂_subset fun i _ ↦
    (sobolevWaveFrontSet_smul_subset s _ _).trans (subset_iUnion_of_subset i subset_rfl)

/-- **Independence of the frame.** For every basis `b` of `F`, the `H^s` singular support of `T`
is the union of the `H^s` singular supports of the frame components `bᵢ* ∘ T`. -/
theorem vectorSobolevSingularSupport_eq_iUnion_basis (s : ℝ) (b : Module.Basis ι ℂ F)
    (T : 𝓓'(Ω, F)) :
    T.vectorSobolevSingularSupport s =
      ⋃ i, (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).sobolevSingularSupport
        s := by
  simp only [← fst_image_vectorSobolevWaveFrontSet, vectorSobolevWaveFrontSet_eq_iUnion_basis s b,
    image_iUnion, fst_image_sobolevWaveFrontSet]

/-- **Independence of the frame.** For every basis `b` of `F`, a point of `Ω` lies outside the
`H^s` singular support of `T` exactly when every frame component `bᵢ* ∘ T` is `H^s` near it. -/
theorem notMem_vectorSobolevSingularSupport_iff_forall_basis {s : ℝ} (b : Module.Basis ι ℂ F)
    {T : 𝓓'(Ω, F)} {x : E} (hx : x ∈ Ω) :
    x ∉ T.vectorSobolevSingularSupport s ↔
      ∀ i, (mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallySobolevAt
        s x := by
  simp [vectorSobolevSingularSupport_eq_iUnion_basis s b, hx]

end Frame

/-! ### Point masses -/

end Distribution
