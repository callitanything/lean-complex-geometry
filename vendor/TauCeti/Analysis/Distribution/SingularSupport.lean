/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/SingularSupport.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.Support
import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.Distribution.Restriction

/-!
# The singular support of a distribution

The *singular support* of a distribution `T` on an open set `Ω` consists of the points of `Ω`
near which `T` is not a smooth function: `x ∉ singularSupport T` when there are an open
neighbourhood `U` of `x` and a function `f` smooth on `U` with `T φ = ∫ φ • f` for every real test
function `φ` supported in `U`. It is a relatively closed subset of `Ω` contained in the support of
`T`.

Off its singular support, `T` is one smooth function: the local smooth representatives agree on
overlaps, because a continuous function is determined by its integrals against test functions,
and glue to a function smooth on `Ω \ singularSupport T`. In particular `T` has empty singular
support exactly when it is a function smooth on `Ω`. This is the form in which regularity
theorems, such as elliptic regularity, give smooth solutions.

## Main declarations

* `Distribution.singularSupport`: the singular support of a distribution.
* `Distribution.exists_isOpen_subset_diff_singularSupport`: off the singular support, `T` is a
  smooth function on a neighbourhood that also avoids the singular support.
* `Distribution.isOpen_diff_singularSupport`: the singular support is closed in `Ω`.
* `Distribution.singularSupport_subset_dsupport`: it lies in the support.
* `Distribution.singularSupport_ofFun_eq_empty`: a function smooth on `Ω` has empty singular
  support.
* `Distribution.singularSupport_add_subset`, `Distribution.singularSupport_sum_subset`: the
  singular support of a sum lies in the union of the singular supports of the summands.
* `Distribution.singularSupport_smul_subset`: scalar multiplication does not enlarge the singular
  support.
* `IsUnit.singularSupport_smul`, `Distribution.singularSupport_smul`: multiplication by a unit,
  in particular by a nonzero scalar, preserves the singular support.
* `Distribution.exists_contDiffOn_apply_eq_integral`: a distribution is a smooth function off its
  singular support.
* `Distribution.singularSupport_eq_empty_iff`: the singular support is empty exactly when the
  distribution is a function smooth on `Ω`.
* `Distribution.singularSupport_mapCLM_subset`: a continuous linear map of the values does not
  enlarge the singular support.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.2.
-/

public section

noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped Distributions ContDiff

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- The **singular support** of a distribution `T` on `Ω`: the points `x ∈ Ω` having no open
neighbourhood `U` on which `T` is a smooth function, that is, no function `f` smooth on `U` with
`T φ = ∫ φ • f` for every real test function `φ` supported in `U`. -/
def singularSupport (T : 𝓓'(Ω, F)) : Set E :=
  {x | x ∈ Ω ∧ ¬ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ f : E → F, ContDiffOn ℝ ∞ f U ∧
    ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y}

@[simp]
theorem mem_singularSupport_iff {T : 𝓓'(Ω, F)} {x : E} :
    x ∈ T.singularSupport ↔ x ∈ Ω ∧ ¬ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ f : E → F,
      ContDiffOn ℝ ∞ f U ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y :=
  Iff.rfl

/-- A point of `Ω` lies outside the singular support of `T` exactly when `T` is a smooth function
on an open neighbourhood of it. -/
theorem notMem_singularSupport_iff {T : 𝓓'(Ω, F)} {x : E} (hx : x ∈ Ω) :
    x ∉ T.singularSupport ↔ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ f : E → F,
      ContDiffOn ℝ ∞ f U ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y := by
  simp [hx]

/-- The singular support lies in `Ω`. -/
theorem singularSupport_subset (T : 𝓓'(Ω, F)) : T.singularSupport ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- A point of `Ω` outside the singular support of `T` has an open neighbourhood, itself outside
the singular support, on which `T` is a smooth function. -/
theorem exists_isOpen_subset_diff_singularSupport {T : 𝓓'(Ω, F)} {x : E}
    (hx : x ∈ (Ω : Set E) \ T.singularSupport) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ (Ω : Set E) \ T.singularSupport ∧ ∃ f : E → F,
      ContDiffOn ℝ ∞ f U ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y := by
  obtain ⟨U, hU, hxU, f, hf, hT⟩ := (notMem_singularSupport_iff hx.1).1 hx.2
  exact ⟨U ∩ Ω, hU.inter Ω.isOpen, ⟨hxU, hx.1⟩,
    fun y hy ↦ ⟨hy.2, fun hys ↦ hys.2 ⟨U, hU, hy.1, f, hf, hT⟩⟩, f,
    hf.mono inter_subset_left, fun φ hφ ↦ hT φ (hφ.trans inter_subset_left)⟩

/-- The singular support is closed in `Ω`: the points of `Ω` near which `T` is smooth form an
open set. -/
theorem isOpen_diff_singularSupport (T : 𝓓'(Ω, F)) :
    IsOpen ((Ω : Set E) \ T.singularSupport) :=
  isOpen_iff_forall_mem_open.2 fun _ hx ↦
    let ⟨U, hU, hxU, hUW, _⟩ := exists_isOpen_subset_diff_singularSupport hx
    ⟨U, hUW, hU, hxU⟩

section SMul

variable {M : Type*} [Monoid M] [DistribMulAction M F] [SMulCommClass ℝ M F]
  [ContinuousConstSMul M F]

end SMul

/-! ### The distribution is a smooth function off its singular support -/

section Gluing

end Gluing

end Distribution
