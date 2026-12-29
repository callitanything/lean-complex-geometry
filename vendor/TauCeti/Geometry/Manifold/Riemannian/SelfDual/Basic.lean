/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/SelfDual/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.LinearAlgebra.Eigenspace.Involution

/-!
# Self-dual and anti-self-dual forms on an oriented Riemannian manifold

Let `M` be an oriented Riemannian manifold of dimension `k + k` with `k` even, for instance a
four-manifold and `k = 2`. On each exterior-form fibre `Λᵏ T*_x M`, the Hodge star
(`TauCeti.formHodgeStarCLM`) is an involution, splitting the fibre orthogonally into its `+1` and
`-1` eigenspaces `Λ⁺_x` (`TauCeti.selfDualSubspace`) and `Λ⁻_x` (`TauCeti.antiSelfDualSubspace`)
via the projections `P±_x = (1 ± ⋆) / 2` (`TauCeti.selfDualProjCLM`, `TauCeti.antiSelfDualProjCLM`,
and their codomain-restricted linear counterparts `TauCeti.selfDualProj`,
`TauCeti.antiSelfDualProj`). When `0 < k`, both fibre subspaces have dimension
`(k + k).choose k / 2`: three for two-forms on a four-manifold.

Globally, in even middle degree, the Hodge star `⋆` of middle-degree forms
(`TauCeti.RoughForm.hodgeStar`) is an involution, `⋆⋆ = 1`. Its `+1` and `-1` eigenspaces are the
**self-dual** forms `Ω⁺` (`TauCeti.RoughForm.selfDualForms`) and the **anti-self-dual** forms `Ω⁻`
(`TauCeti.RoughForm.antiSelfDualForms`), the rough sections of the eigenbundles `Λ⁺` and `Λ⁻` of
`Λᵏ T*M`. In every middle degree, a form decomposes algebraically as `α = α⁺ + α⁻` into its
self-dual part `α⁺ = (α + ⋆α) / 2` (`TauCeti.RoughForm.selfDualPart`) and its anti-self-dual part
`α⁻ = (α - ⋆α) / 2` (`TauCeti.RoughForm.antiSelfDualPart`); when `k` is even, these are the
projections `(1 ± ⋆) / 2` onto `Ω±`, and `Ω⁺ ⊕ Ω⁻` is all of the middle-degree forms.

Since `⋆` is a pointwise isometry, self-dual and anti-self-dual covectors are orthogonal in every
middle degree, and `⟨α, β⟩ = ⟨P⁺ α, P⁺ β⟩ + ⟨P⁻ α, P⁻ β⟩` (`|α|² = |α⁺|² + |α⁻|²`). In every
middle degree, the wedge square is `α ∧ α = (|α⁺|² - |α⁻|²) vol`. For the curvature `F` of a
connection on a four-manifold this compares the integral of `F ∧ F`, a characteristic number, with
the energies of `F⁺` and `F⁻`; the curvature equation of the Seiberg–Witten equations prescribes
the self-dual part `F⁺`.

For a `C^n` metric on a `C^(n+1)` manifold both `(1 ± ⋆) / 2` maps preserve `C^n` forms; on smooth
forms they are `TauCeti.SmoothForm.selfDualPart` and `TauCeti.SmoothForm.antiSelfDualPart`, which
for even `k` project onto the smooth self-dual and anti-self-dual forms
`TauCeti.SmoothForm.selfDualForms` and `TauCeti.SmoothForm.antiSelfDualForms`. Reversing the
orientation negates `⋆` and so exchanges the two parts
(`TauCeti.RoughForm.selfDualPart_neg_orientation`,
`TauCeti.RoughForm.antiSelfDualPart_neg_orientation`).

The integrated energy identities and their applications to closed and exact forms are in
`TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy`.

## Main definitions

* `TauCeti.selfDualSubspace`, `TauCeti.antiSelfDualSubspace`: the fibrewise `+1` and `-1`
  eigenspaces `Λ⁺_x, Λ⁻_x ⊆ Λᵏ T*_x M` of the Hodge star.
* `TauCeti.selfDualProjCLM`, `TauCeti.antiSelfDualProjCLM`, `TauCeti.selfDualProj`,
  `TauCeti.antiSelfDualProj`: the fibrewise operators `(1 ± ⋆) / 2` on `Λᵏ T*_x M`, and for even
  `k` their codomain-restricted projections onto `Λ±_x`.
* `TauCeti.RoughForm.selfDualForms`, `TauCeti.RoughForm.antiSelfDualForms`: the `+1` and `-1`
  eigenspaces of the Hodge star of middle-degree forms.
* `TauCeti.RoughForm.selfDualPart`, `TauCeti.RoughForm.antiSelfDualPart`: the maps
  `α ↦ (α ± ⋆α) / 2` (projections onto `Ω±` when `k` is even).
* `TauCeti.SmoothForm.selfDualPart`, `TauCeti.SmoothForm.antiSelfDualPart`: the corresponding
  `(1 ± ⋆) / 2` maps on smooth forms.
* `TauCeti.SmoothForm.selfDualForms`, `TauCeti.SmoothForm.antiSelfDualForms`: the smooth
  self-dual and anti-self-dual forms, the `+1` and `-1` eigenspaces of the Hodge star of smooth
  middle-degree forms.

## Main results

* `TauCeti.isCompl_selfDualSubspace_antiSelfDualSubspace`,
  `TauCeti.alternatingFormInner_eq_zero_of_mem_selfDualSubspace_of_mem_antiSelfDualSubspace`,
  `TauCeti.alternatingFormInner_eq_add_selfDualProjCLM_antiSelfDualProjCLM`: for even `k` each
  fibre splits orthogonally as `Λ⁺_x ⊕ Λ⁻_x`, and in every middle degree the Gram pairing
  satisfies `⟨α, β⟩ = ⟨P⁺_x α, P⁺_x β⟩ + ⟨P⁻_x α, P⁻_x β⟩`.
* `TauCeti.finrank_selfDualSubspace`, `TauCeti.finrank_antiSelfDualSubspace`,
  `TauCeti.finrank_selfDualSubspace_two`, `TauCeti.finrank_antiSelfDualSubspace_two`: the fibre
  dimensions `(k + k).choose k / 2` for even `0 < k`, and `3` for `k = 2`.
* `TauCeti.RoughForm.isProj_selfDualPart`, `TauCeti.RoughForm.isProj_antiSelfDualPart`: for even
  `k`, the projections onto `Ω⁺` and `Ω⁻`, with kernels `Ω⁻` and `Ω⁺`.
* `TauCeti.RoughForm.isCompl_selfDualForms_antiSelfDualForms`: for even `k`, `Ω⁺ ⊕ Ω⁻` is all of
  the middle-degree forms.
* `TauCeti.RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_of_mem_selfDualForms` and its
  anti-self-dual counterpart express the pairing with a Hodge eigenform as a signed wedge.
* `TauCeti.RoughForm.alternatingFormInner_eq_zero_of_mem_selfDualForms`: self-dual and
  anti-self-dual forms are pointwise orthogonal.
* `TauCeti.RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms`,
  `TauCeti.RoughForm.alternatingFormInner_antiSelfDualPart_of_mem_antiSelfDualForms`: pairing with
  a self-dual, or anti-self-dual, form sees only the self-dual, or anti-self-dual, part.
* `TauCeti.RoughForm.alternatingFormInner_self_eq_add`: `|α|² = |α⁺|² + |α⁻|²` pointwise in every
  middle degree.
* `TauCeti.RoughForm.wedge_self_apply`: `α ∧ α = (|α⁺|² - |α⁻|²) vol` in every middle degree.
* `TauCeti.RoughForm.map_proj_selfDualForms`, `TauCeti.RoughForm.map_proj_antiSelfDualForms`: the
  values at `x` of rough (anti-)self-dual forms are `selfDualSubspace o x` and
  `antiSelfDualSubspace o x`.
* `TauCeti.IsSmoothForm.selfDualPart`, `TauCeti.IsSmoothForm.antiSelfDualPart`: the `(1 ± ⋆) / 2`
  maps preserve `C^n` forms.
* `TauCeti.SmoothForm.isProj_selfDualPart`, `TauCeti.SmoothForm.isProj_antiSelfDualPart`: for even
  `k`, on smooth forms they are the projections onto the smooth `Ω⁺` and `Ω⁻`, which are the smooth
  forms lying in the rough `Ω⁺` and `Ω⁻` (`TauCeti.SmoothForm.coe_mem_selfDualForms_iff`).
* `TauCeti.SmoothForm.selfDualPart_wedge_zero_right`,
  `TauCeti.SmoothForm.alternatingFormEquiv_symm_selfDualPart`,
  `TauCeti.SmoothForm.hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms`: right
  `C^∞(M)`-linearity and fibrewise `k`-vector characterization of smooth self-dual forms.

## References

* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. R. Soc. Lond. A 362 (1978), 425–461, §1.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University
  Press (1990), §1.1.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Fibrewise

variable {k : ℕ}

/-! ### Fibrewise self-dual and anti-self-dual subspaces -/

/-- The subspace `Λ⁺_x` of self-dual real `k`-forms at `x`, defined as the `+1`-eigenspace of the
fibrewise Hodge star `formHodgeStarCLM o rfl x`. -/
def selfDualSubspace (o : Manifold.Orientation I M (Fin (k + k))) (x : M) :
    Submodule ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  Module.End.eigenspace
    (formHodgeStarCLM o rfl x : Module.End ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) 1

/-- A covector `α ∈ Λᵏ T*_x M` lies in `selfDualSubspace o x` if and only if `⋆α = α`. -/
@[simp]
theorem mem_selfDualSubspace_iff {o : Manifold.Orientation I M (Fin (k + k))} {x : M}
    {α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} :
    α ∈ selfDualSubspace o x ↔ formHodgeStarCLM o rfl x α = α := by
  rw [selfDualSubspace, Module.End.mem_eigenspace_iff, one_smul]
  rfl

/-- In an even middle degree, `formHodgeStarCLM` is an involution on every fibre. -/
theorem formHodgeStarCLM_involutive (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k)
    (x : M) :
    Function.Involutive (formHodgeStarCLM o rfl x) :=
  fun α ↦ congr($(formHodgeStarCLM_comp_self_of_even o hk x) α)

/-! ### Fibrewise `(1 ± ⋆) / 2` operators and eigenprojections -/

/-- The fibrewise continuous linear operator `P⁺_x = (1 + ⋆) / 2` on real `k`-forms at `x`. When
`k` is even, `P⁺_x` is the orthogonal projection onto `selfDualSubspace o x`. -/
def selfDualProjCLM (o : Manifold.Orientation I M (Fin (k + k))) (x : M) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + formHodgeStarCLM o rfl x)

/-- Defining formula `(1 + ⋆) / 2` for `selfDualProjCLM`. -/
theorem selfDualProjCLM_def (o : Manifold.Orientation I M (Fin (k + k))) (x : M) :
    selfDualProjCLM o x =
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + formHodgeStarCLM o rfl x) :=
  (rfl)

/-- Explicit formula `(α + ⋆α) / 2` for `selfDualProjCLM`. -/
theorem selfDualProjCLM_apply (o : Manifold.Orientation I M (Fin (k + k))) (x : M)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    selfDualProjCLM o x α = (2⁻¹ : ℝ) • (α + formHodgeStarCLM o rfl x α) :=
  (rfl)

/-- The codomain-restricted linear projection `P⁺_x : Λᵏ T*_x M →ₗ[ℝ] Λ⁺_x` onto the self-dual
subspace in an even middle degree. -/
def selfDualProj (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k) (x : M) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] selfDualSubspace o x :=
  letI := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  Module.End.eigenProjOfInvolutive
    (g := (formHodgeStarCLM o rfl x : Module.End ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    (formHodgeStarCLM_involutive o hk x) (one_mul (1 : ℝ))

/-- Coercing `selfDualProj` back to the ambient exterior-form fibre gives `selfDualProjCLM`. -/
@[simp]
theorem coe_selfDualProj_apply (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k)
    (x : M) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (selfDualProj o hk x α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) = selfDualProjCLM o x α := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  -- `dsimp`/`unfold` leaves `(selfDualSubspace o x).addCommMonoid` unreduced inside the
  -- `LinearMap` instance argument, making the goal ill-typed at `implicit` transparency for `rw`.
  change (Module.End.eigenProjOfInvolutive
    (g := (formHodgeStarCLM o rfl x : Module.End ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
    (formHodgeStarCLM_involutive o hk x) (one_mul (1 : ℝ)) α :
    TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) = selfDualProjCLM o x α
  rw [Module.End.coe_eigenProjOfInvolutive_apply, invOf_eq_inv, one_smul,
    ContinuousLinearMap.coe_coe, selfDualProjCLM_apply]

/-- In an even middle degree, `selfDualProjCLM` maps every covector into `selfDualSubspace o x`. -/
theorem selfDualProjCLM_mem_selfDualSubspace (o : Manifold.Orientation I M (Fin (k + k)))
    (hk : Even k) (x : M) (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    selfDualProjCLM o x α ∈ selfDualSubspace o x :=
  coe_selfDualProj_apply o hk x α ▸ (selfDualProj o hk x α).property

/-- `selfDualProjCLM` fixes every self-dual covector. -/
@[simp]
theorem selfDualProjCLM_eq_self_of_mem {o : Manifold.Orientation I M (Fin (k + k))} {x : M}
    {α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hα : α ∈ selfDualSubspace o x) :
    selfDualProjCLM o x α = α := by
  rw [selfDualProjCLM_apply, mem_selfDualSubspace_iff.mp hα, ← two_smul ℝ α,
    inv_smul_smul₀ two_ne_zero]

/-- In an even middle degree, the range of `selfDualProjCLM` is `selfDualSubspace o x`. -/
@[simp]
theorem range_selfDualProjCLM (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k)
    (x : M) :
    (selfDualProjCLM o x).range = selfDualSubspace o x := by
  ext α
  refine ⟨?_, fun hα ↦ ⟨α, selfDualProjCLM_eq_self_of_mem hα⟩⟩
  rintro ⟨β, rfl⟩
  exact selfDualProjCLM_mem_selfDualSubspace o hk x β

/-! ### Fibre dimensions -/

/-- Twice the dimension of `selfDualSubspace o x` is `(k + k).choose k` in an even positive middle
degree. -/
theorem two_mul_finrank_selfDualSubspace (o : Manifold.Orientation I M (Fin (k + k)))
    (hk : Even k) (hk₀ : 0 < k) (x : M) :
    2 * finrank ℝ (selfDualSubspace o x) = (k + k).choose k := by
  let := o.fact_finrank_tangentSpace x
  have heq : (formHodgeStarCLM o rfl x : Module.End ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) =
      ((o.orientationAt x).formHodgeStar (o.fact_finrank_tangentSpace x).out.symm :
        Module.End ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) := by
    ext α v
    simp [formHodgeStarCLM_apply]
  rw [selfDualSubspace, heq]
  exact (o.orientationAt x).two_mul_finrank_eigenspace_formHodgeStar_one hk hk₀ _

/-- **Rank of `Λ⁺`**: in an even positive middle degree, each fibre `selfDualSubspace o x` has
dimension `(k + k).choose k / 2`. -/
theorem finrank_selfDualSubspace (o : Manifold.Orientation I M (Fin (k + k)))
    (hk : Even k) (hk₀ : 0 < k) (x : M) :
    finrank ℝ (selfDualSubspace o x) = (k + k).choose k / 2 := by
  have h := two_mul_finrank_selfDualSubspace o hk hk₀ x
  omega

/-- **On an oriented Riemannian four-manifold, `Λ⁺` has rank three.** -/
@[simp]
theorem finrank_selfDualSubspace_two (o : Manifold.Orientation I M (Fin (2 + 2))) (x : M) :
    finrank ℝ (selfDualSubspace o x) = 3 := by
  rw [finrank_selfDualSubspace o even_two Nat.zero_lt_two x]
  decide

end Fibrewise

variable {k : ℕ} (o : Manifold.Orientation I M (Fin (k + k)))

namespace RoughForm

/-! ### Self-dual and anti-self-dual forms -/

/-- The **self-dual** middle-degree forms `Ω⁺`: the `+1` eigenspace of the Hodge star, the forms
with `⋆α = α`. -/
def selfDualForms : Submodule ℝ (RoughForm I M ℝ k) :=
  Module.End.eigenspace (hodgeStar o rfl) 1

/-- The **anti-self-dual** middle-degree forms `Ω⁻`: the `-1` eigenspace of the Hodge star, the
forms with `⋆α = -α`. -/
def antiSelfDualForms : Submodule ℝ (RoughForm I M ℝ k) :=
  Module.End.eigenspace (hodgeStar o rfl) (-1)

variable {o} in
/-- A form is self-dual exactly when `⋆α = α`. -/
@[simp]
theorem mem_selfDualForms {α : RoughForm I M ℝ k} :
    α ∈ selfDualForms o ↔ hodgeStar o rfl α = α := by
  rw [selfDualForms, Module.End.mem_eigenspace_iff, one_smul]

variable {o} in
/-- A form is anti-self-dual exactly when `⋆α = -α`. -/
@[simp]
theorem mem_antiSelfDualForms {α : RoughForm I M ℝ k} :
    α ∈ antiSelfDualForms o ↔ hodgeStar o rfl α = -α := by
  rw [antiSelfDualForms, Module.End.mem_eigenspace_iff, neg_one_smul]

variable {o} in
/-- A rough middle-degree form is self-dual if and only if its value at every point lies in
`selfDualSubspace o x`. -/
theorem mem_selfDualForms_iff_forall_mem_selfDualSubspace {φ : RoughForm I M ℝ k} :
    φ ∈ selfDualForms o ↔ ∀ x, φ x ∈ selfDualSubspace o x := by
  simp [funext_iff, ← hodgeStar_eq_formHodgeStarCLM]

/-- The **self-dual part** `α⁺ = (α + ⋆α) / 2` of a middle-degree form. -/
def selfDualPart : RoughForm I M ℝ k →ₗ[ℝ] RoughForm I M ℝ k :=
  (2⁻¹ : ℝ) • (LinearMap.id + hodgeStar o rfl)

/-- The **anti-self-dual part** `α⁻ = (α - ⋆α) / 2` of a middle-degree form. -/
def antiSelfDualPart : RoughForm I M ℝ k →ₗ[ℝ] RoughForm I M ℝ k :=
  (2⁻¹ : ℝ) • (LinearMap.id - hodgeStar o rfl)

/-- The self-dual part as an explicit combination of `α` and `⋆α`. -/
theorem selfDualPart_apply (α : RoughForm I M ℝ k) :
    selfDualPart o α = (2⁻¹ : ℝ) • (α + hodgeStar o rfl α) :=
  (rfl)

/-- The anti-self-dual part as an explicit combination of `α` and `⋆α`. -/
theorem antiSelfDualPart_apply (α : RoughForm I M ℝ k) :
    antiSelfDualPart o α = (2⁻¹ : ℝ) • (α - hodgeStar o rfl α) :=
  (rfl)

/-- Reversing the orientation exchanges the self-dual and anti-self-dual parts. -/
@[simp]
theorem selfDualPart_neg_orientation (α : RoughForm I M ℝ k) :
    selfDualPart (-o) α = antiSelfDualPart o α := by
  rw [selfDualPart_apply, antiSelfDualPart_apply, hodgeStar_neg_orientation, sub_eq_add_neg]

/-- The self-dual part of a form is supported in the support of the form. -/
theorem tsupport_selfDualPart_subset (α : RoughForm I M ℝ k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (selfDualPart o α) ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α :=
  -- Supports are read in the model fibre; state the vanishing in the tangent fibre at `x`.
  closure_mono fun x hx hα ↦ hx
    (by simp [selfDualPart_apply, show α x = 0 from hα] : selfDualPart o α x = 0)

/-- A middle-degree form is the sum of its self-dual and anti-self-dual parts. -/
@[simp]
theorem selfDualPart_add_antiSelfDualPart (α : RoughForm I M ℝ k) :
    selfDualPart o α + antiSelfDualPart o α = α := by
  rw [selfDualPart_apply, antiSelfDualPart_apply]
  module

/-- The Hodge star of a middle-degree form is the difference of its self-dual and anti-self-dual
parts. -/
theorem selfDualPart_sub_antiSelfDualPart (α : RoughForm I M ℝ k) :
    selfDualPart o α - antiSelfDualPart o α = hodgeStar o rfl α := by
  rw [selfDualPart_apply, antiSelfDualPart_apply]
  module

/-- The self-dual part is self-dual: `⋆α⁺ = α⁺`. -/
@[simp]
theorem hodgeStar_selfDualPart (hk : Even k) (α : RoughForm I M ℝ k) :
    hodgeStar o rfl (selfDualPart o α) = selfDualPart o α := by
  rw [selfDualPart_apply, map_smul, map_add, hodgeStar_hodgeStar_of_even o hk, add_comm]

/-- The self-dual part of a form vanishes exactly when the form is anti-self-dual. -/
@[simp]
theorem ker_selfDualPart : LinearMap.ker (selfDualPart o) = antiSelfDualForms o := by
  ext α
  rw [LinearMap.mem_ker, selfDualPart_apply, mem_antiSelfDualForms, smul_eq_zero,
    eq_neg_iff_add_eq_zero, add_comm (hodgeStar o rfl α)]
  simp

/-! ### Pointwise orthogonality and the wedge square -/

/-- **The wedge square of a middle-degree form**: `α ∧ α = (|α⁺|² - |α⁻|²) vol`, where `vol` is
the Riemannian volume form. -/
theorem wedge_self_apply (α : RoughForm I M ℝ k) (x : M)
    (v : Fin (k + k) → TangentSpace I x) :
    α.wedge α x v =
      (alternatingFormInner (TangentSpace I x) k (selfDualPart o α x) (selfDualPart o α x) -
        alternatingFormInner (TangentSpace I x) k (antiSelfDualPart o α x)
          (antiSelfDualPart o α x)) * riemannianVolumeForm o x v := by
  rw [wedge_self_apply_eq_alternatingFormInner_hodgeStar o]
  congr 1
  have hα : α x = selfDualPart o α x + antiSelfDualPart o α x := by
    rw [← Pi.add_apply, selfDualPart_add_antiSelfDualPart]
  have hs : hodgeStar o rfl α x = selfDualPart o α x - antiSelfDualPart o α x := by
    rw [← Pi.sub_apply, selfDualPart_sub_antiSelfDualPart]
  rw [hs, hα]
  simp only [map_add, map_sub, LinearMap.add_apply]
  rw [alternatingFormInner_comm (selfDualPart o α x) (antiSelfDualPart o α x)]
  ring

/-! ### The fibres of `Λ⁺` and `Λ⁻` -/

end RoughForm

/-! ### Smooth forms -/

section Smooth

variable {n : WithTop ℕ∞} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- The self-dual part of a `C^n` form is `C^n`, for a `C^n` metric on a `C^(n+1)` manifold. -/
theorem IsSmoothForm.selfDualPart {α : RoughForm I M ℝ k} (hα : IsSmoothForm I n α) :
    IsSmoothForm I n (RoughForm.selfDualPart o α) :=
  (hα.add (hα.hodgeStar o rfl)).smul _

/-- The anti-self-dual part of a `C^n` form is `C^n`, for a `C^n` metric on a `C^(n+1)`
manifold. -/
theorem IsSmoothForm.antiSelfDualPart {α : RoughForm I M ℝ k} (hα : IsSmoothForm I n α) :
    IsSmoothForm I n (RoughForm.antiSelfDualPart o α) := by
  rw [RoughForm.antiSelfDualPart_apply, sub_eq_add_neg]
  exact (hα.add (hα.hodgeStar o rfl).neg).smul _

end Smooth

namespace SmoothForm

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The self-dual part `α⁺ = (α + ⋆α) / 2` of a smooth middle-degree form. -/
def selfDualPart : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  haveI : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  (RoughForm.selfDualPart o).restrict fun α hα ↦
    ((SmoothForm.isSmoothForm ⟨α, hα⟩).selfDualPart o).mem_smoothBundleForms

/-- The anti-self-dual part `α⁻ = (α - ⋆α) / 2` of a smooth middle-degree form. -/
def antiSelfDualPart : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  haveI : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  (RoughForm.antiSelfDualPart o).restrict fun α hα ↦
    ((SmoothForm.isSmoothForm ⟨α, hα⟩).antiSelfDualPart o).mem_smoothBundleForms

/-- The self-dual part of a smooth form is that of the underlying rough form. -/
@[simp]
theorem coe_selfDualPart (α : SmoothForm I M ℝ k) :
    (selfDualPart o α : RoughForm I M ℝ k) = RoughForm.selfDualPart o α :=
  (rfl)

/-- The self-dual part of a smooth form is `(α + ⋆α) / 2`. -/
theorem selfDualPart_apply (α : SmoothForm I M ℝ k) :
    selfDualPart o α = (2⁻¹ : ℝ) • (α + hodgeStar o rfl α) := by
  apply Subtype.ext
  simp only [coe_selfDualPart, Submodule.coe_smul, Submodule.coe_add, coe_hodgeStar,
    RoughForm.selfDualPart_apply]

/-- The anti-self-dual part of a smooth form is that of the underlying rough form. -/
@[simp]
theorem coe_antiSelfDualPart (α : SmoothForm I M ℝ k) :
    (antiSelfDualPart o α : RoughForm I M ℝ k) = RoughForm.antiSelfDualPart o α :=
  (rfl)

/-- A smooth middle-degree form is the sum of its self-dual and anti-self-dual parts. -/
@[simp]
theorem selfDualPart_add_antiSelfDualPart (α : SmoothForm I M ℝ k) :
    selfDualPart o α + antiSelfDualPart o α = α :=
  Subtype.ext (RoughForm.selfDualPart_add_antiSelfDualPart o α)

/-- The self-dual part of a smooth form is self-dual: `⋆α⁺ = α⁺`. -/
@[simp]
theorem hodgeStar_selfDualPart (hk : Even k) (α : SmoothForm I M ℝ k) :
    hodgeStar o rfl (selfDualPart o α) = selfDualPart o α :=
  Subtype.ext <| by
    rw [coe_hodgeStar, coe_selfDualPart, RoughForm.hodgeStar_selfDualPart o hk]

/-- Reversing the orientation exchanges the self-dual and anti-self-dual parts of smooth forms. -/
@[simp]
theorem selfDualPart_neg_orientation (α : SmoothForm I M ℝ k) :
    selfDualPart (-o) α = antiSelfDualPart o α :=
  Subtype.ext (RoughForm.selfDualPart_neg_orientation o α)

/-- The **self-dual** smooth middle-degree forms `Ω⁺`: the `+1` eigenspace of the Hodge star, the
smooth forms with `⋆α = α`. -/
def selfDualForms : Submodule ℝ (SmoothForm I M ℝ k) :=
  Module.End.eigenspace (hodgeStar o rfl) 1

instance instAddCommGroupSelfDualForms : AddCommGroup (selfDualForms o) :=
  Submodule.addCommGroup _

instance instModuleSelfDualForms : Module ℝ (selfDualForms o) :=
  Submodule.module _

variable {o} in
/-- A smooth form is self-dual exactly when `⋆α = α`. -/
@[simp]
theorem mem_selfDualForms {α : SmoothForm I M ℝ k} :
    α ∈ selfDualForms o ↔ hodgeStar o rfl α = α := by
  rw [selfDualForms, Module.End.mem_eigenspace_iff, one_smul]

/-- A smooth self-dual form of positive middle degree is coclosed exactly when it is closed. -/
theorem codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms
    (o : Manifold.Orientation I M (Fin ((k + 1) + (k + 1))))
    {γ : SmoothForm I M ℝ (k + 1)} (hγ : γ ∈ selfDualForms o) :
    codifferential o rfl γ = 0 ↔ mextDerivₗ I (k + 1) γ = 0 := by
  have hstar := mem_selfDualForms.mp hγ
  constructor
  · intro h
    -- The sign in ⋆d*γ = (-1)^(k+1) d⋆γ is nonzero, and ⋆γ = γ.
    have hs := hodgeStar_codifferential o rfl (by omega) γ
    rw [h, map_zero, hstar] at hs
    exact (smul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · intro h
    simp [codifferential_apply o rfl (by omega), hstar, h]

variable {o} in
/-- A smooth form is self-dual exactly when it is self-dual as a rough form. -/
theorem coe_mem_selfDualForms_iff {α : SmoothForm I M ℝ k} :
    (α : RoughForm I M ℝ k) ∈ RoughForm.selfDualForms o ↔ α ∈ selfDualForms o := by
  rw [RoughForm.mem_selfDualForms, mem_selfDualForms, ← coe_hodgeStar, SetLike.coe_eq_coe]

/-- The self-dual part of a smooth form is self-dual. -/
theorem selfDualPart_mem_selfDualForms (hk : Even k) (α : SmoothForm I M ℝ k) :
    selfDualPart o α ∈ selfDualForms o :=
  mem_selfDualForms.2 (hodgeStar_selfDualPart o hk α)

/-- `SmoothForm.selfDualPart` commutes with right multiplication by a smooth zero-form. -/
theorem selfDualPart_wedge_zero_right (φ : SmoothForm I M ℝ k) (f : SmoothForm I M ℝ 0) :
    selfDualPart o (wedge φ f) = wedge (selfDualPart o φ) f := by
  apply Subtype.ext
  funext x
  ext v
  simp only [coe_selfDualPart, RoughForm.selfDualPart_apply, wedge_apply_zero_right,
    Pi.smul_apply, Pi.add_apply, _root_.smul_apply,
    _root_.add_apply, smul_eq_mul]
  have hh := congrArg (fun ψ : SmoothForm I M ℝ k ↦ ψ.val x v)
    (hodgeStar_wedge_zero_right o rfl φ f)
  simp only [coe_hodgeStar, wedge_apply_zero_right] at hh
  rw [hh]
  ring

/-- Under `alternatingFormEquiv`, `SmoothForm.selfDualPart` acts fibrewise as `(1 / 2) (y + ⋆y)` on
`⋀ᵏ T_x M`. -/
theorem alternatingFormEquiv_symm_selfDualPart (η : SmoothForm I M ℝ k) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     (alternatingFormEquiv (TangentSpace I x) k).symm ((selfDualPart o η).val x)) =
      (letI := o.fact_finrank_tangentSpace x
       (2⁻¹ : ℝ) • ((alternatingFormEquiv (TangentSpace I x) k).symm (η.val x) +
         (o.orientationAt x).hodgeStar (o.fact_finrank_tangentSpace x).out.symm
           ((alternatingFormEquiv (TangentSpace I x) k).symm (η.val x)))) := by
  let _ := o.fact_finrank_tangentSpace x
  apply (alternatingFormEquiv (TangentSpace I x) k).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, map_add,
    ← (o.orientationAt x).formHodgeStar_alternatingFormEquiv, LinearEquiv.apply_symm_apply,
    coe_selfDualPart, RoughForm.selfDualPart_apply, Pi.smul_apply, Pi.add_apply,
    RoughForm.hodgeStar_apply]

/-- Every smooth self-dual `k`-form `η ∈ selfDualForms o` corresponds at `x` to a self-dual
`k`-vector under `alternatingFormEquiv`. -/
theorem hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms
    {η : SmoothForm I M ℝ k} (hη : η ∈ selfDualForms o) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     (o.orientationAt x).hodgeStar (o.fact_finrank_tangentSpace x).out.symm
       ((alternatingFormEquiv (TangentSpace I x) k).symm (η.val x))) =
      (letI := o.fact_finrank_tangentSpace x
       (alternatingFormEquiv (TangentSpace I x) k).symm (η.val x)) := by
  let _ := o.fact_finrank_tangentSpace x
  apply (alternatingFormEquiv (TangentSpace I x) k).injective
  rw [← (o.orientationAt x).formHodgeStar_alternatingFormEquiv, LinearEquiv.apply_symm_apply]
  simpa only [coe_hodgeStar, RoughForm.hodgeStar_apply] using
    congrArg (fun ψ : SmoothForm I M ℝ k ↦ ψ.val x) (mem_selfDualForms.1 hη)

/-- The self-dual part of a compactly supported smooth form is compactly supported. -/
theorem selfDualPart_mem_compactlySupportedForms {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    selfDualPart o α ∈ compactlySupportedForms I M k :=
  (mem_compactlySupportedForms I).mpr (((mem_compactlySupportedForms I).mp hα).of_isClosed_subset
    (_root_.isClosed_tsupport _) (RoughForm.tsupport_selfDualPart_subset o α.val))

/-- The anti-self-dual part of a compactly supported smooth form is compactly supported. -/
theorem antiSelfDualPart_mem_compactlySupportedForms {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    antiSelfDualPart o α ∈ compactlySupportedForms I M k := by
  simpa only [selfDualPart_neg_orientation] using selfDualPart_mem_compactlySupportedForms (-o) hα

end SmoothForm

end TauCeti
