/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/Support.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.DifferentialForm.Const

/-!
# Localization of distributions and the augmentation

Let `Ω` be an open subset of a real normed space `E`. Mathlib's `dsupport T`
of a map `T` on test functions is the complement of the union of the open sets on which `T`
vanishes. For an additive map on test functions, such as a distribution or a current, the
*localization principle* says that `T` vanishes on that union, so on the complement of its
support. Consequently `T φ` depends only on the germ of `φ` along `dsupport T`, `T` vanishes
exactly when its support is empty, and the support of a sum lies in the union of the supports.

When `E` is finite-dimensional and `dsupport T` is a compact subset of `Ω`, a test `χ` equal to one
near `dsupport T` exists (`Distribution.exists_eventually_eq_one_nhdsSet_dsupport_iff`), and
`T (χ • c)` is independent of that cutoff for every vector `c`. This value is the *augmentation*
`augmentation T c`: the pairing of a compactly supported distribution with the constant function
`c`. For degree-zero currents and `c` the unit `0`-form it is the augmentation of the current, the
total coefficient of a finite sum of point masses. No constant test function is inserted into the
domain of `T`: when no such cutoff exists, for instance when the support of `T` is not a compact
subset of `Ω`, `augmentation T c` is the junk value zero. On an infinite-dimensional space every
test function is zero, so every augmentation is zero. The augmentation of an additive map is
additive in `c`, and that of a linear map is homogeneous in `c`. The augmentation is homogeneous in
the map, and on maps whose supports are compact subsets of `Ω` it is also additive in the map. When
`E` is finite-dimensional it sends the point evaluation `φ ↦ ℓ (φ x)` to `ℓ c`. It vanishes on the
boundary `T ∘ d` of a current, because the exterior derivative of a cutoff equal to one vanishes
near the support.

## Main declarations

* `Distribution.IsVanishingOn.zero`, `Distribution.IsVanishingOn.neg`,
  `Distribution.IsVanishingOn.add`, `Distribution.IsVanishingOn.sub`,
  `Distribution.IsVanishingOn.smul`: maps vanishing on a set form a subspace.
* `Distribution.dsupport_zero`, `Distribution.dsupport_neg`, `Distribution.dsupport_smul_subset`,
  `Distribution.dsupport_smul_of_ne_zero`: support under zero, negation, and scalar multiplication.
* `Distribution.isVanishingOn_of_forall_inter`: an additive map on test functions vanishes on an
  open set if it vanishes on its intersections with an open cover of `Ω`.
* `Distribution.isVanishingOn_compl_dsupport`: an additive map on test functions vanishes on the
  complement of its support; `Distribution.isVanishingOn_iff_disjoint_dsupport` is the resulting
  characterization of the open sets on which it vanishes.
* `Distribution.dsupport_comp_subset_of_disjoint`: the support of `T ∘ P` lies in a closed set `S`
  when `P` takes tests supported off `S` to tests supported off the support of `T`.
* `Distribution.map_eq_map_of_eventuallyEq`: tests that agree near the support have equal values;
  by `Distribution.map_eq_map_of_forall_eventuallyEq` it suffices that they agree near each point
  of the support in `Ω`.
* `Distribution.dsupport_eq_empty_iff`, `Distribution.eq_zero_of_dsupport_subset_empty`: an
  additive map on test functions vanishes when and only when its support is empty.
* `Distribution.dsupport_comp_subset_of_tsupport_subset`: precomposing with an operator that does
  not enlarge supports shrinks the support.
* `Distribution.dsupport_comp_subset_inter_of_tsupport_subset`,
  `Distribution.dsupport_comp_smulLeftCLM_subset`,
  `Distribution.dsupport_comp_smulLeftCLMOfContDiffOn_subset`,
  `Distribution.dsupport_comp_cutoffCLM_subset`,
  `Distribution.dsupport_comp_monoCLM_subset`,
  `Distribution.isCompact_dsupport_and_subset_of_eventually_eq_one`,
  `Distribution.exists_eventually_eq_one_nhdsSet_dsupport_iff`,
  `Distribution.isCompact_dsupport_apply_apply`,
  `Distribution.isCompact_dsupport_comp_evalCLM_comp_toBoundedContinuousFunctionCLM`: support under
  smooth multiples and cutoffs, open/regularity restriction, existence of a test cutoff equal to
  one near the support, and compactness of point-evaluation support.
* `Distribution.exists_cutoff_abs_le_one`: a cutoff equal to one near the support of `T` can be
  replaced by one with `|ψ| ≤ 1` and the same germ, supported in any neighbourhood of that support.
* `Distribution.augmentation`: the pairing `T (χ • c)` with a cutoff `χ` equal to one near the
  support; `Distribution.augmentation_eq` is its independence of the cutoff.
* `Distribution.augmentation_eq_zero_of_not_finiteDimensional`: on an infinite-dimensional `E`
  every augmentation is zero.
* `Distribution.augmentation_comp_extDerivCLM`,
  `Distribution.not_exists_comp_extDerivCLM_eq_of_augmentation_ne_zero`,
  `Distribution.not_exists_comp_extDerivCLM_eq_comp_evalCLM`: the augmentation of a boundary is
  zero, obstructing compactly supported fillings of currents with nonzero augmentation (in
  particular, for finite-dimensional `E`, nonzero point currents).
* `Distribution.dsupport_ofFun_subset_tsupport`: the distribution of a function is supported in
  the closed support of the function, and `Distribution.ae_eq_zero_of_notMem_dsupport_ofFun`: for
  finite-dimensional `E`, a locally integrable function vanishes almost everywhere on the part of
  `Ω` outside the support of its distribution.
* `Distribution.subset_dsupport_ofFun_const`: for finite-dimensional `E`, a nonzero constant
  function is supported on all of `Ω`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.2 (localization and
  support) and §2.3 (distributions with compact support).
* H. Federer, *Geometric Measure Theory*, §4.1.7 (support of a current).
-/

public section

open Set Filter TopologicalSpace ContinuousLinearMap
open scoped Distributions Topology

namespace Distribution

section Basic

variable {α β 𝓕 R V : Type*} [FunLike 𝓕 α β] [TopologicalSpace α] [Zero β]

/-- The distributional support of the zero map is empty. -/
@[simp]
theorem dsupport_zero [Zero V] : dsupport (0 : 𝓕 → V) = ∅ :=
  univ_disjoint.1 (IsVanishingOn.disjoint_dsupport (fun _ _ ↦ rfl) isOpen_univ)

end Basic

variable {E F V 𝓕 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

section Localization

variable [AddCommMonoid V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)
  {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓖 𝓓^{n}(Ω, F) V]

/-- **Localization principle.** An additive map on test functions that vanishes on each member of
a family of open sets vanishes on their union. -/
theorem isVanishingOn_iUnion {ι : Type*} {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hT : ∀ i, IsVanishingOn T (U i)) : IsVanishingOn T (⋃ i, U i) := by
  intro φ hφ
  obtain ⟨s, ψ, hψ, hsum, -⟩ := φ.exists_sum_subordinate U hU hφ
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hT i (ψ i) (hψ i)

/-- An additive map on test functions that vanishes on each member of a set of open sets vanishes
on their union. -/
theorem isVanishingOn_sUnion {S : Set (Set E)} (hS : ∀ s ∈ S, IsOpen s ∧ IsVanishingOn T s) :
    IsVanishingOn T (⋃₀ S) := by
  rw [sUnion_eq_iUnion]
  exact isVanishingOn_iUnion T (fun s ↦ (hS s s.property).1) fun s ↦ (hS s s.property).2

/-- An additive map on test functions vanishes on the complement of its support. -/
theorem isVanishingOn_compl_dsupport : IsVanishingOn T (dsupport T)ᶜ := by
  rw [dsupport_compl_eq]
  exact isVanishingOn_sUnion T fun s hs ↦ ⟨hs.2, hs.1⟩

/-- An additive map on test functions vanishes on an open set exactly when that set is disjoint
from its support. -/
theorem isVanishingOn_iff_disjoint_dsupport {s : Set E} (hs : IsOpen s) :
    IsVanishingOn T s ↔ Disjoint s (dsupport T) :=
  ⟨fun h ↦ h.disjoint_dsupport hs,
    fun h ↦ (isVanishingOn_compl_dsupport T).mono h.subset_compl_right⟩

/-- An additive map on test functions vanishes on every test whose support is disjoint from its
support. -/
theorem map_eq_zero_of_disjoint_dsupport {φ : 𝓓^{n}(Ω, F)}
    (h : Disjoint (tsupport φ) (dsupport T)) : T φ = 0 :=
  isVanishingOn_compl_dsupport T φ h.subset_compl_right

/-- An additive map on test functions vanishes exactly when its support is empty. -/
theorem dsupport_eq_empty_iff : dsupport T = ∅ ↔ ⇑T = 0 :=
  ⟨fun h ↦ funext fun φ ↦ map_eq_zero_of_disjoint_dsupport T (by simp [h]),
    fun h ↦ univ_disjoint.1 <|
      (isVanishingOn_iff_disjoint_dsupport T isOpen_univ).1 fun φ _ ↦ congrFun h φ⟩

end Localization

section Add

variable [AddZeroClass V]

end Add

section Group

variable [AddCommGroup V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)

/-- The value of an additive map on test functions depends only on the germ of the test along the
support of the map. -/
theorem map_eq_map_of_eventuallyEq {φ ψ : 𝓓^{n}(Ω, F)}
    (h : (φ : E → F) =ᶠ[𝓝ˢ (dsupport T)] ψ) : T φ = T ψ := by
  obtain ⟨U, hU, hTU, hφψ⟩ := mem_nhdsSet_iff_exists.1 h
  rw [← sub_eq_zero, ← map_sub]
  refine map_eq_zero_of_disjoint_dsupport T (Disjoint.mono_left ?_ hTU.disjoint_compl_left)
  refine closure_minimal (fun x hx hxU ↦ hx ?_) hU.isClosed_compl
  have hx' : φ x = ψ x := hφψ hxU
  simp [hx']

end Group

section SmoothMultiple

variable [Zero V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [ZeroHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)

end SmoothMultiple

section Cutoff

variable [Zero V]

end Cutoff

section CurrentExtension

open TestFunction

end CurrentExtension

section Augmentation

variable [Zero V]

end Augmentation

section AugmentationConst

end AugmentationConst

section AugmentationGroup

variable [AddCommGroup V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)
  {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓖 𝓓^{n}(Ω, F) V]

variable [FiniteDimensional ℝ E]

end AugmentationGroup

section Module

variable {𝕜 : Type*} [DivisionRing 𝕜] [AddCommMonoid V] [Module 𝕜 V]

end Module

section Boundary

variable [AddCommGroup V] {k : ℕ} [FunLike 𝓕 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) V]
  [AddMonoidHomClass 𝓕 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) V] (T : 𝓕)

end Boundary

section Obstruction

variable [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] {k : ℕ}

end Obstruction

section OfFun

open MeasureTheory Measure

variable [MeasurableSpace E]

section OpensMeasurableSpace

variable [OpensMeasurableSpace E]

end OpensMeasurableSpace

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] {μ : Measure E}

variable [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]

end OfFun

end Distribution
