/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Banach.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Exact preimages from approximate preimages

Banach's open mapping theorem is proved in two steps. Baire's theorem first shows that every
point of the target is approximately the image of a point of controlled norm; a geometric
series then upgrades these approximate preimages to exact ones, using completeness of the
domain. Mathlib only states the composite theorem
`ContinuousLinearMap.exists_preimage_norm_le`, whose hypothesis is surjectivity.

This file isolates the second step, so that other sources of approximate preimages can be fed
into it. The main application is the case where the closure of the image of every ball contains a
ball, as happens when the adjoint is bounded below; this is how surjectivity is recovered in the
closed-range theorem. The scalar actions need no compatibility with the norms; only additivity
and continuity of the map enter the argument.

The file also records the form of the open mapping theorem used to invert operators pointwise:
a bijective continuous linear map between Banach spaces is invertible. It also identifies
Mathlib's equivalence `ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl`, which the open mapping
theorem builds from an injective map and a complement of its range, with the underlying
coproduct map. Finally, it records the consequence of the closed graph theorem used to turn
regularity statements into estimates: a map between Banach spaces whose values all lie in the
range of an injective bounded map `g` is bounded after composing with `g⁻¹`. For instance, if
every solution of an elliptic equation with data in one Banach space lies in a smaller Banach space
of more regular functions, then the solution is bounded in the smaller space by the data.

## Main declarations

* `ContinuousLinearMap.exists_preimage_norm_le_of_approx`: approximate preimages of norm at most
  `C * ‖y‖` with relative error `r < 1` give exact preimages of norm at most `C / (1 - r) * ‖y‖`.
* `ContinuousLinearMap.exists_preimage_norm_le_of_mem_closure`: if every `y` lies in the closure of
  the image of the closed ball of radius `C * ‖y‖`, then for every `C' > C`, every `y` has a
  preimage of norm at most `C' * ‖y‖`.
* `ContinuousLinearMap.coe_coprodSubtypeLEquivOfIsCompl`: Mathlib's equivalence
  `f.coprodSubtypeLEquivOfIsCompl` of `E × G` with `F`, for an injective `f` whose range has
  the complement `G`, is `f.coprod G.subtypeL` as a continuous linear map.
* `ContinuousLinearMap.isInvertible_iff_bijective`: by the open mapping theorem, a continuous
  linear map between Banach spaces is invertible exactly when it is bijective.
* `ContinuousLinearMap.exists_comp_eq_of_range_le_range`: by the closed graph theorem, if the
  range of `f` lies in the range of an injective `g`, then `f` factors as `g ∘ h` with `h` a
  continuous linear map.
* `ContinuousLinearMap.exists_norm_le_of_range_le_range`: under the same hypotheses, the solutions
  `y` of `g y = f x` are bounded by a constant multiple of `‖x‖`.
* `ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq`: if moreover `f` is
  injective and the two ranges are equal, `g⁻¹ ∘ f` is a continuous linear equivalence.
* `LinearMap.continuous_of_injective_comp_eq`: by the closed graph theorem, a linear map `e`
  between Banach spaces is continuous when `g ∘ e = f` for continuous maps `f` and `g` into a
  Hausdorff space with `g` injective.
* `ContinuousLinearMap.spectrum_restrictScalars`: realification preserves the spectrum of an
  operator on a Banach space.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., Lemma 4.13.

The series argument follows the second half of the proof of Mathlib's
`ContinuousLinearMap.exists_preimage_norm_le`.
-/

public section

open Function Metric Set Filter Finset Topology

namespace ContinuousLinearMap

variable {𝕜 𝕜' : Type*} [Semiring 𝕜] [Semiring 𝕜'] {σ : 𝕜 →+* 𝕜'}
variable {E : Type*} [SeminormedAddCommGroup E] [Module 𝕜 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [Module 𝕜' F]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The equivalence `f.coprodSubtypeLEquivOfIsCompl h hker` of `E × G` with `F`, given by an
injective `f` whose range has the complement `G`, is `f.coprod G.subtypeL` as a continuous linear
map. -/
@[simp]
theorem coe_coprodSubtypeLEquivOfIsCompl (f : E →L[𝕜] F) {G : Submodule 𝕜 F}
    (h : IsCompl f.range G) [CompleteSpace G] (hker : f.ker = ⊥) :
    (f.coprodSubtypeLEquivOfIsCompl h hker : E × G →L[𝕜] F) = f.coprod G.subtypeL :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

/-- By the open mapping theorem, a continuous linear map between Banach spaces is invertible, that
is, a continuous linear equivalence, exactly when it is bijective. -/
theorem isInvertible_iff_bijective {f : E →L[𝕜] F} : f.IsInvertible ↔ Bijective f :=
  ⟨IsInvertible.bijective, fun h ↦ ⟨.ofBijective f (LinearMap.ker_eq_bot.2 h.1)
    (LinearMap.range_eq_top.2 h.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩⟩

end ContinuousLinearMap

namespace LinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E G X : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] [TopologicalSpace X] [T2Space X]

/-- **Continuity through an injective continuous map.** Let `e : E →ₗ[𝕜] G` be a linear map
between Banach spaces, and let `f : E → X` and `g : G → X` be continuous maps into a Hausdorff
space with `g` injective and `g ∘ e = f`. Then `e` is continuous: its graph is the closed set of
pairs `(x, y)` with `g y = f x`, so the closed graph theorem applies. -/
theorem continuous_of_injective_comp_eq (e : E →ₗ[𝕜] G) {f : E → X} {g : G → X}
    (hf : Continuous f) (hg : Continuous g) (hg_inj : Injective g) (h : ∀ x, g (e x) = f x) :
    Continuous e := by
  refine e.continuous_of_isClosed_graph ?_
  have : (e.graph : Set (E × G)) = {q | g q.2 = f q.1} := by
    ext q
    simp only [SetLike.mem_coe, mem_graph_iff, mem_ofPred_eq, ← h q.1, hg_inj.eq_iff]
  rw [this]
  exact isClosed_eq (hg.comp continuous_snd) (hf.comp continuous_fst)

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- **Realification preserves the spectrum** of a bounded operator on a Banach space over a normed
`ℝ`-algebra `𝕜`, for any real algebra structure on the operators compatible with the `𝕜`-action:
by Banach's inverse mapping theorem an operator is invertible exactly when it is bijective, and the
realification has the same underlying function. -/
theorem spectrum_restrictScalars (T : E →L[𝕜] E) :
    spectrum ℝ (T.restrictScalars ℝ) = spectrum ℝ T := by
  have h (r : ℝ) : ⇑(algebraMap ℝ (E →L[ℝ] E) r - T.restrictScalars ℝ) =
      ⇑(algebraMap ℝ (E →L[𝕜] E) r - T) := by
    ext x
    simp [IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E), Algebra.algebraMap_eq_smul_one]
  ext r
  simp only [spectrum.mem_iff, isUnit_iff_bijective, h]

end ContinuousLinearMap
