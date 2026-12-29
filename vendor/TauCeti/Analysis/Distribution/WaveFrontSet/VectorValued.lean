/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/WaveFrontSet/VectorValued.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.SingularSupport
public import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The wave front set of a vector-valued distribution

Let `F` be a complex normed space and `T : 𝓓'(Ω, F)` a distribution with values in `F`. Each
complex-linear functional `ℓ : F →L[ℂ] ℂ` gives a complex component `ℓ ∘ T : 𝓓'(Ω, ℂ)`, and the
**wave front set** of `T` (`Distribution.vectorWaveFrontSet`) is the union of the wave front sets
of these components. When `F` is finite dimensional and `(bᵢ)` is a basis of `F` (a frame), every
component is a linear combination of the frame components `bᵢ* ∘ T`, so the wave front set of `T`
is the union of the wave front sets of the frame components, for any frame
(`Distribution.vectorWaveFrontSet_eq_iUnion_basis`). This is the definition used for distributions
with values in a vector bundle, where `T` is localized in a chart and trivialized by a frame; the
results here show that it does not depend on the frame.

Moreover, for finite-dimensional `F`, a single cutoff and a single cone witness microlocal
smoothness of all components at once (`Distribution.notMem_vectorWaveFrontSet_iff`): `(x, ξ)` lies
outside the wave front set of `T` exactly when some test function `φ` with `φ x ≠ 0` has localized
Fourier transforms `η ↦ (ℓ ∘ T) (φ e_η)` rapidly decreasing in one open cone around `ξ` for every
`ℓ`.

A change of frame by a smooth function `G : E → (F →L[ℂ] F')` multiplies `T` by `G`. Writing `G`
in a real basis `(Aᵢ)` of the finite-dimensional space `F →L[ℂ] F'` as `G = ∑ gᵢ Aᵢ` with smooth
real coefficients `gᵢ`, the product `G T` is the distribution `∑ Aᵢ (gᵢ T)`. The wave front set of
such a sum is contained in that of `T`
(`Distribution.vectorWaveFrontSet_sum_mapCLM_smulLeftCLM_subset`).

## Main declarations

* `Distribution.vectorWaveFrontSet T`: the wave front set of an `F`-valued distribution.
* `Distribution.vectorWaveFrontSet_eq_waveFrontSet`: for `F = ℂ` it is the wave front set of `T`.
* `Distribution.vectorWaveFrontSet_eq_iUnion_basis`: it is the union of the wave front sets of the
  frame components, for every basis of a finite-dimensional `F`.
* `Distribution.notMem_vectorWaveFrontSet_iff`: for finite-dimensional `F`, one cutoff and one
  cone serve all components.
* `Distribution.isOpen_diff_vectorWaveFrontSet`, `Distribution.smul_mem_vectorWaveFrontSet_iff`:
  it is closed in `Ω × (E \ {0})` for finite-dimensional `F`, and conic.
* `Distribution.exists_isOpen_cone_forall_notMem_vectorWaveFrontSet`: a point outside it has a
  neighbourhood `U × Γ` outside it, with `Γ` an open cone.
* `Distribution.exists_isOpen_cone_forall_notMem_vectorWaveFrontSet_span`: if `(x, ±ξ)` are
  outside it, so is `U × Γ` for an open cone `Γ` containing the nonzero multiples of `ξ`.
* `Distribution.notMem_vectorWaveFrontSet_of_forall_re_inner`,
  `Distribution.isMicrolocallySmoothAt_re_inner_of_notMem_vectorWaveFrontSet`: for values in a
  complex inner product space, `(x, ±ξ)`, with `x ∈ Ω` and `ξ ≠ 0`, lie outside it exactly when
  the real parts `Re ⟪w, T⟫` of all components are microlocally smooth at `(x, ±ξ)`.
* `Distribution.sum_mapCLM_toSpanSingleton_coord`: `T` is the sum of its frame components times the
  basis vectors.
* `Distribution.mapCLM_coord_sum_mapCLM_toSpanSingleton`: conversely, the frame components of
  `∑ᵢ bᵢ uᵢ` are the `u i`.
* `Distribution.fst_image_vectorWaveFrontSet`: for finite-dimensional `F`, its projection to the
  positions is the singular support, which is therefore the union of the singular supports of the
  frame components (`Distribution.singularSupport_eq_iUnion_basis`).
* `Distribution.vectorWaveFrontSet_mapCLM_subset`, `Distribution.vectorWaveFrontSet_mapCLM_equiv`:
  a complex-linear map of the values does not enlarge it, and an isomorphism preserves it.
* `Distribution.vectorWaveFrontSet_sum_mapCLM_smulLeftCLM_subset`: a sum `∑ᵢ Aᵢ (gᵢ T)` of
  complex-linear maps `Aᵢ` applied to smooth multiples `gᵢ T` has wave front set contained in
  that of `T`.
* `Distribution.vectorWaveFrontSet_add_subset`,
  `Distribution.vectorWaveFrontSet_smulLeftCLM_subset`,
  `Distribution.vectorWaveFrontSet_restrictCLM`,
  `Distribution.vectorWaveFrontSet_compCLMOfContinuousLinearEquiv`: sums, smooth multiples,
  restriction to open subsets and linear changes of coordinates.
* `Distribution.vectorWaveFrontSet_mapCLM_toSpanSingleton_delta`: the point mass `δ_{x₀} v` with
  `v ≠ 0` has wave front set `{x₀} × (E \ {0})`.
* `Distribution.mapCLM_restrictScalars_mapCLM_toSpanSingleton_delta`: the components of a point
  mass.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.1 (the wave front set of a vector-valued distribution as the union over its
  components).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace TestFunction
open scoped Distributions Topology ContDiff InnerProduct

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-! ### Scalar distributions -/

/-! ### Linear maps of the values -/

/-! ### Scalar multiples -/

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-! ### Sums -/

/-! ### Smooth multiples, restriction and linear changes of coordinates -/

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

/-! ### Frames -/

section Frame

variable [FiniteDimensional ℂ F] {ι : Type*}

omit [FiniteDimensional ℝ E] in
/-- Every component of `T` is a linear combination of its frame components: in a basis `b`,
`ℓ ∘ T = ∑ᵢ ℓ (bᵢ) • (bᵢ* ∘ T)`. -/
theorem mapCLM_eq_sum_basis [Fintype ι] (b : Module.Basis ι ℂ F) (ℓ : F →L[ℂ] ℂ)
    (T : 𝓓'(Ω, F)) :
    mapCLM (ℓ.restrictScalars ℝ) T =
      ∑ i, ℓ (b i) • mapCLM ((b.coord i).toContinuousLinearMap.restrictScalars ℝ) T := by
  ext φ
  calc ℓ (T φ) = ℓ (∑ i, b.repr (T φ) i • b i) := by rw [b.sum_repr]
    _ = _ := by
      rw [map_sum]
      simp [mul_comm]

omit [FiniteDimensional ℝ E] in
/-- **Assembling frame components.** For a basis `b` of `F` and distributions `u i`, the frame
components `bⱼ* ∘ T` of `T = ∑ᵢ bᵢ uᵢ` are the `u j`. -/
theorem mapCLM_coord_sum_mapCLM_toSpanSingleton [Fintype ι] (b : Module.Basis ι ℂ F)
    (u : ι → 𝓓'(Ω, ℂ)) (j : ι) :
    mapCLM ((b.coord j).toContinuousLinearMap.restrictScalars ℝ)
      (∑ i, mapCLM ((ContinuousLinearMap.toSpanSingleton ℂ (b i)).restrictScalars ℝ) (u i)) =
      u j := by
  ext φ
  classical
  simp [Finsupp.single_apply]

end Frame

/-! ### Point masses -/

end FiniteDimensional

end Distribution
