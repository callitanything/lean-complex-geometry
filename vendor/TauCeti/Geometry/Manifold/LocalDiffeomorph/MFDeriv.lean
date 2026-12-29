/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/LocalDiffeomorph/MFDeriv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentials of a partial diffeomorphism

The differentials of a partial diffeomorphism and of its inverse are mutually inverse at
corresponding points, as for a global diffeomorphism
(`Diffeomorph.mfderiv_symm_apply_mfderiv_apply`). The differential at a point of the source is a
linear equivalence, as for a global diffeomorphism (`Diffeomorph.isInvertible_mfderiv`), so for a
partial diffeomorphism into a normed space the differential read in that space is bijective. On the
open source of a partial diffeomorphism the differential within the source is the differential.
More generally, this holds at any point of an open partial homeomorphism where it and its inverse
are differentiable.

For partial diffeomorphisms `ψ`, `χ`, `φ` into normed spaces, such as charts, the transitions
`ψ ∘ φ⁻¹` are differentiable, and their derivatives compose by the chain rule.

The same holds for a local diffeomorphism `f` at `x` and its chosen local inverse
`IsLocalDiffeomorphAt.localInverse`, at every point of the domain of that local inverse, not just
at `f x`.

## Main results

* `IsLocalDiffeomorphAt.finrank_eq`: a local diffeomorphism of nonzero regularity has source
  and target model spaces of equal dimension.
* `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_symm_mfderiv_apply`,
  `IsLocalDiffeomorphAt.mfderiv_mfderivToContinuousLinearEquiv_symm_apply`: the inverse of the
  differential of a local diffeomorphism, `(df_x)⁻¹`, undoes `df_x` on either side.

* `OpenPartialHomeomorph.mfderiv_symm_apply_mfderiv_apply`,
  `OpenPartialHomeomorph.mfderiv_apply_mfderiv_symm_apply`: where an open partial homeomorphism
  and its inverse are differentiable, their differentials are mutually inverse.
* `OpenPartialHomeomorph.mfderiv_symm_apply_of_hasMFDerivAt_id`: if an open partial homeomorphism
  into its model space has the identity as differential at a point sent to `0`, so does its inverse
  at `0`.
* `OpenPartialHomeomorph.mvfderiv_eq_fderiv_symm_trans_comp`: for open partial homeomorphisms
  `ψ₁`, `ψ₂` into normed spaces, the differential of `ψ₂` is that of `ψ₁` followed by the
  derivative of the transition `ψ₂ ∘ ψ₁⁻¹`.
* `OpenPartialHomeomorph.mfderiv_symm_eq_mfderiv_symm_comp_fderiv_symm_trans`: dually, the
  differential of `ψ₁⁻¹` is the derivative of the transition `ψ₂ ∘ ψ₁⁻¹` followed by the
  differential of `ψ₂⁻¹`.
* `OpenPartialHomeomorph.mfderiv_symm_comp_fderiv_comp_comp_symm`: the chain rule for a map read
  in charts `ψ` and `φ`: the derivative of `φ ∘ f ∘ ψ⁻¹` followed by the differential of `φ⁻¹` is
  the differential of `ψ⁻¹` followed by that of `f`.
* `PartialDiffeomorph.mfderivWithin_source`: the differential within the source is the differential.
* `PartialDiffeomorph.mfderiv_symm_apply_mfderiv_apply`: the differential of the inverse undoes the
  differential.
* `PartialDiffeomorph.mfderiv_apply_mfderiv_symm_apply`: the differential undoes the differential of
  the inverse.
* `PartialDiffeomorph.isInvertible_mfderiv`: the differential at a point of the source is a
  linear equivalence.
* `PartialDiffeomorph.mfderiv_symm_trans_apply_mfderiv_apply`: for partial diffeomorphisms `Φ₁`,
  `Φ₂` out of the same manifold, the differential of `Φ₂ ∘ Φ₁⁻¹` carries that of `Φ₁` to that of
  `Φ₂`.
* `PartialDiffeomorph.mfderiv_trans`: the chain rule for composites of partial diffeomorphisms.
* `PartialDiffeomorph.mfderiv_trans_symm_apply`: if `Φ₁` and `Φ₂` have the same value and
  differential at `x`, the comparison `Φ₂⁻¹ ∘ Φ₁` has the identity as differential there.
* `PartialDiffeomorph.bijective_mvfderiv`: for a partial diffeomorphism into a normed space, the
  differential read in that space is bijective at a point of the source.
* `PartialDiffeomorph.hasDerivAt_comp_symm_of_mfderiv_eq_zero`: at a critical point of a map into a
  normed space, read through a partial diffeomorphism into a normed space, the derivative along a
  curve `t ↦ φ⁻¹ (L t)` vanishes.
* `OpenPartialHomeomorph.hasFDerivAt_comp_symm_trans`: the chain rule for transitions
  `ψ₀ ∘ ψ₂⁻¹ = (ψ₀ ∘ ψ₁⁻¹) ∘ (ψ₁ ∘ ψ₂⁻¹)` of open partial homeomorphisms into normed spaces.
* `OpenPartialHomeomorph.contDiffOn_symm_trans_of_contMDiffOn`: the transition `ψ₂ ∘ ψ₁⁻¹` is
  `C^n` on its source when `ψ₂` and `ψ₁⁻¹` are.
* `OpenPartialHomeomorph.contDiffOn_symm_trans_and_symm_of_contMDiffOn`: the transition
  `ψ₂ ∘ ψ₁⁻¹` and its inverse are `C^n` when `ψ₁`, `ψ₂` and their inverses are.
* `PartialDiffeomorph.differentiableAt_comp_symm`: for partial diffeomorphisms into normed spaces,
  the transition `ψ ∘ φ⁻¹` is differentiable.
* `PartialDiffeomorph.fderiv_comp_symm_eq_comp`: the derivatives of transitions compose, the
  chain rule `D(ψ ∘ φ⁻¹) = D(ψ ∘ χ⁻¹) ∘ D(χ ∘ φ⁻¹)`.
* `PartialDiffeomorph.mvfderiv_eq_zero_iff_fderiv_comp_symm_eq_zero`: a map into a normed space
  is critical at a point exactly when its coordinate expression through a partial diffeomorphism
  onto a normed space is critical at the image point.
* `PartialDiffeomorph.exists_norm_fderiv_comp_symm_le_mul_norm_fderiv_comp_extChartAt_symm`: on a
  boundaryless manifold, the differential of a `C¹` map into a normed space read through a partial
  diffeomorphism onto a normed space is bounded by a multiple of the one read in the preferred
  chart.
* `IsLocalDiffeomorphAt.mfderiv_apply_mfderiv_localInverse_apply`,
  `IsLocalDiffeomorphAt.mfderiv_localInverse_apply_mfderiv_apply`: the differentials of a local
  diffeomorphism and of its chosen local inverse are mutually inverse at corresponding points near
  the base point.
-/

public section

open Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞}

namespace OpenPartialHomeomorph

/-- The differential of the inverse of an open partial homeomorphism undoes its differential at a
point of the source where both are differentiable. -/
theorem mfderiv_symm_apply_mfderiv_apply (Φ : OpenPartialHomeomorph M N) {x : M}
    (hx : x ∈ Φ.source) (hΦ : MDifferentiableAt I J Φ x)
    (hΦs : MDifferentiableAt J I Φ.symm (Φ x)) (v : TangentSpace I x) :
    mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x v) = v := by
  have hcomp := mfderiv_comp x hΦs hΦ
  have heq : (Φ.symm ∘ Φ : M → M) =ᶠ[𝓝 x] id :=
    eventually_of_mem (Φ.open_source.mem_nhds hx) fun z hz ↦ Φ.left_inv hz
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  exact (DFunLike.congr_fun hcomp v).symm

section Transition

variable {V₀ V₁ V₂ : Type*} [NormedAddCommGroup V₀] [NormedSpace 𝕜 V₀]
  [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]

/-- The transition `ψ₂ ∘ ψ₁⁻¹` between open partial homeomorphisms from `M` into normed spaces is
`C^n` on its source when `ψ₂` is `C^n` on its source and `ψ₁⁻¹` is `C^n` on its target. -/
theorem contDiffOn_symm_trans_of_contMDiffOn {ψ₁ : OpenPartialHomeomorph M V₁}
    {ψ₂ : OpenPartialHomeomorph M V₂} (hψ₂ : ContMDiffOn I 𝓘(𝕜, V₂) n ψ₂ ψ₂.source)
    (hψ₁ : ContMDiffOn 𝓘(𝕜, V₁) I n ψ₁.symm ψ₁.target) :
    ContDiffOn 𝕜 n (ψ₁.symm.trans ψ₂) (ψ₁.symm.trans ψ₂).source := by
  rw [trans_source, coe_trans]
  exact contMDiffOn_iff_contDiffOn.1 (hψ₂.comp (hψ₁.mono Set.inter_subset_left) fun _ hy ↦ hy.2)

/-- The transition `ψ₂ ∘ ψ₁⁻¹` between open partial homeomorphisms from `M` into normed spaces is
`C^n` on its source, and its inverse `ψ₁ ∘ ψ₂⁻¹` is `C^n` on its target, when `ψ₁`, `ψ₂` and their
inverses are `C^n`. -/
theorem contDiffOn_symm_trans_and_symm_of_contMDiffOn {ψ₁ : OpenPartialHomeomorph M V₁}
    {ψ₂ : OpenPartialHomeomorph M V₂} (hψ₁ : ContMDiffOn I 𝓘(𝕜, V₁) n ψ₁ ψ₁.source)
    (hψ₁s : ContMDiffOn 𝓘(𝕜, V₁) I n ψ₁.symm ψ₁.target)
    (hψ₂ : ContMDiffOn I 𝓘(𝕜, V₂) n ψ₂ ψ₂.source)
    (hψ₂s : ContMDiffOn 𝓘(𝕜, V₂) I n ψ₂.symm ψ₂.target) :
    ContDiffOn 𝕜 n (ψ₁.symm.trans ψ₂) (ψ₁.symm.trans ψ₂).source ∧
      ContDiffOn 𝕜 n (ψ₁.symm.trans ψ₂).symm (ψ₁.symm.trans ψ₂).target := by
  refine ⟨contDiffOn_symm_trans_of_contMDiffOn hψ₂ hψ₁s, ?_⟩
  rw [trans_symm_eq_symm_trans_symm, symm_symm]
  exact contDiffOn_symm_trans_of_contMDiffOn hψ₁ hψ₂s

end Transition

/-- **The chain rule for a change of chart into a normed space.** Let `ψ₁` and `ψ₂` be open
partial homeomorphisms from `M` into normed spaces `F` and `F'`, and let `w` lie in the source of
the transition `ψ₂ ∘ ψ₁⁻¹`. If `ψ₁` is differentiable at `ψ₁⁻¹ w` and the transition at `w`, then
the differential of `ψ₂` at `ψ₁⁻¹ w`, read in `F'`, is that of `ψ₁` followed by the derivative of
the transition at `w`. -/
theorem mvfderiv_eq_fderiv_symm_trans_comp {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] {ψ₁ : OpenPartialHomeomorph M F} {ψ₂ : OpenPartialHomeomorph M F'} {w : F}
    (hw : w ∈ (ψ₁.symm.trans ψ₂).source) (hψ₁ : MDifferentiableAt I 𝓘(𝕜, F) ψ₁ (ψ₁.symm w))
    (hΘ : DifferentiableAt 𝕜 (ψ₁.symm.trans ψ₂) w) :
    mvfderiv I ψ₂ (ψ₁.symm w) =
      (fderiv 𝕜 (ψ₁.symm.trans ψ₂) w).comp (mvfderiv I ψ₁ (ψ₁.symm w)) := by
  have hw' : w ∈ ψ₁.target ∧ ψ₁.symm w ∈ ψ₂.source := by simpa using hw
  -- Near `ψ₁⁻¹ w`, the chart `ψ₂` is the transition after `ψ₁`.
  have hev : (ψ₂ : M → F') =ᶠ[𝓝 (ψ₁.symm w)] (ψ₁.symm.trans ψ₂) ∘ ψ₁ := by
    filter_upwards [ψ₁.open_source.mem_nhds (ψ₁.map_target hw'.1)] with y hy
    simp [ψ₁.left_inv hy]
  have hΘ' : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, F') (ψ₁.symm.trans ψ₂) (ψ₁ (ψ₁.symm w)) := by
    rw [ψ₁.right_inv hw'.1]
    exact hΘ.mdifferentiableAt
  ext v
  rw [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hev.mfderiv_eq, mfderiv_comp _ hΘ' hψ₁,
    ψ₁.right_inv hw'.1,
    mfderiv_eq_fderiv]
  -- The casts `tangentSpaceCast` and `NormedSpace.fromTangentSpace` inserted by the chain rule
  -- and by `mfderiv_eq_fderiv` act as the identity by definition.
  rfl

/-- **The chain rule for the inverse of a change of chart.** Let `ψ₁` and `ψ₂` be open partial
homeomorphisms from `M` into normed spaces `F` and `F'`, and let `w` lie in the source of the
transition `ψ₂ ∘ ψ₁⁻¹`. If `ψ₂⁻¹` is differentiable at the image of `w` under the transition and the
transition at `w`, then the differential of `ψ₁⁻¹` at `w` is the derivative of the transition at
`w` followed by the differential of `ψ₂⁻¹`. -/
theorem mfderiv_symm_eq_mfderiv_symm_comp_fderiv_symm_trans {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] {ψ₁ : OpenPartialHomeomorph M F} {ψ₂ : OpenPartialHomeomorph M F'}
    {w : F} (hw : w ∈ (ψ₁.symm.trans ψ₂).source)
    (hψ₂s : MDifferentiableAt 𝓘(𝕜, F') I ψ₂.symm (ψ₁.symm.trans ψ₂ w))
    (hΘ : DifferentiableAt 𝕜 (ψ₁.symm.trans ψ₂) w) :
    mfderiv 𝓘(𝕜, F) I ψ₁.symm w =
      (mfderiv 𝓘(𝕜, F') I ψ₂.symm (ψ₁.symm.trans ψ₂ w)).comp (fderiv 𝕜 (ψ₁.symm.trans ψ₂) w) := by
  -- Near `w`, the inverse of `ψ₁` is the inverse of `ψ₂` after the transition.
  have hev : (ψ₁.symm : F → M) =ᶠ[𝓝 w] ψ₂.symm ∘ (ψ₁.symm.trans ψ₂) := by
    filter_upwards [(ψ₁.symm.trans ψ₂).open_source.mem_nhds hw] with q hq
    have hq' : q ∈ ψ₁.target ∧ ψ₁.symm q ∈ ψ₂.source := by simpa using hq
    simp [ψ₂.left_inv hq'.2]
  rw [hev.mfderiv_eq, mfderiv_comp _ hψ₂s hΘ.mdifferentiableAt, mfderiv_eq_fderiv]
  -- The casts `tangentSpaceCast` and `NormedSpace.fromTangentSpace` inserted by the chain rule
  -- and by `mfderiv_eq_fderiv` act as the identity by definition.
  rfl

end OpenPartialHomeomorph

namespace PartialDiffeomorph

/-- At a critical point `φ⁻¹ (L t₀)` of a map `g` into a normed space, read through a partial
diffeomorphism `φ` into a normed space, the derivative of `g` along the curve `t ↦ φ⁻¹ (L t)`
vanishes at `t₀`. -/
theorem hasDerivAt_comp_symm_of_mfderiv_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hn : n ≠ 0) {g : M → G}
    {L : 𝕜 → F} {t₀ : 𝕜} (hL : DifferentiableAt 𝕜 L t₀) (ht₀ : L t₀ ∈ φ.target)
    (hg : MDifferentiableAt I 𝓘(𝕜, G) g (φ.symm (L t₀)))
    (h0 : mfderiv I 𝓘(𝕜, G) g (φ.symm (L t₀)) = 0) :
    HasDerivAt (fun t ↦ g (φ.symm (L t))) 0 t₀ := by
  have hγ : MDifferentiableAt 𝓘(𝕜) I (fun t ↦ φ.symm (L t)) t₀ :=
    (φ.symm.mdifferentiableAt hn ht₀).comp t₀ (mdifferentiableAt_iff_differentiableAt.2 hL)
  have hd : HasFDerivAt (fun t ↦ g (φ.symm (L t))) (0 : 𝕜 →L[𝕜] G) t₀ := by
    have h := hg.hasMFDerivAt.comp t₀ hγ.hasMFDerivAt
    rwa [h0, ContinuousLinearMap.zero_comp, hasMFDerivAt_iff_hasFDerivAt] at h
  simpa using hd.hasDerivAt

section Transition

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
  {G'' : Type*} [NormedAddCommGroup G''] [NormedSpace 𝕜 G'']

end Transition

end PartialDiffeomorph

namespace IsLocalDiffeomorphAt

variable {f : M → N} {x : M}

end IsLocalDiffeomorphAt
