/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DeRham/Wedge.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The wedge product on de Rham cohomology

By the Leibniz rule `d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • φ ∧ dψ`, the wedge of two closed smooth
real-valued forms is closed, and the wedge of an exact form with a closed form, in either order,
is exact. Hence the wedge descends to a bilinear map
`H^k_dR(M) → H^l_dR(M) → H^(k+l)_dR(M)` on de Rham cohomology, characterized by
`[φ] ∧ [ψ] = [φ ∧ ψ]` on classes of closed forms.

The wedge of two forms is supported in the support of each factor, so it is compactly supported
as soon as either factor is. The same Leibniz argument then shows that the wedge of a closed form
with a compactly supported closed form is compactly supported and closed, and is the exterior
derivative of a compactly supported form as soon as either factor is exact (compactly supported
exact, for the second factor). Hence the wedge also descends to a bilinear map
`H^k_dR(M) → H^l_c(M) → H^(k+l)_c(M)` into compactly supported de Rham cohomology. Followed by
integration, this gives the Poincaré pairing.

The construction applies to manifolds of class `C²` with corners and does not require finite
dimensionality, separation, or completeness of the model space.

## Main declarations

* `TauCeti.SmoothForm.wedge_mem_closedForms`: the wedge of closed forms is closed.
* `TauCeti.SmoothForm.wedge_mpullback_fst_snd_mem_closedForms`: in particular so is the wedge of
  closed forms pulled back from the two factors of a product.
* `TauCeti.SmoothForm.wedgePow_mem_closedForms`: so is every wedge power of a closed form.
* `TauCeti.SmoothForm.wedgePow_sub_wedgePow_mem_exactForms`: wedge powers of cohomologous closed
  forms are cohomologous.
* `TauCeti.SmoothForm.wedge_mem_exactForms_of_left_mem`,
  `TauCeti.SmoothForm.wedge_mem_exactForms_of_right_mem`: the wedge of an exact form with a
  closed form, in either order, is exact.
* `TauCeti.deRhamCohomology.wedge`: the wedge product on de Rham cohomology.
* `TauCeti.deRhamCohomology.wedge_mk`: its value on classes of closed forms.
* `TauCeti.SmoothForm.wedge_mem_compactlySupportedForms`,
  `TauCeti.SmoothForm.wedge_mem_compactlySupportedForms_of_left_mem`: the wedge with a compactly
  supported form, in either order, is compactly supported.
* `TauCeti.SmoothForm.wedge_mem_compactlySupportedClosedForms`,
  `TauCeti.SmoothForm.wedge_mem_exactCompactlySupportedForms_of_left_mem`,
  `TauCeti.SmoothForm.wedge_mem_exactCompactlySupportedForms_of_right_mem`: the compactly
  supported analogues.
* `TauCeti.compactlySupportedDeRhamCohomology.wedge`: the wedge of a de Rham class with a
  compactly supported class, with its value on classes
  `TauCeti.compactlySupportedDeRhamCohomology.wedge_mk`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {k l : ℕ}

namespace SmoothForm

/-- A smooth form which, up to the identification of degrees `n = m + 1`, is the exterior
derivative of a smooth `m`-form `β` has every degree-indexed property that `dβ` has. -/
private theorem of_apply_eq_mextDeriv {n m : ℕ} (h : n = m + 1) {φ : SmoothForm I M ℝ n}
    (β : SmoothForm I M ℝ m)
    (hφ : ∀ x (v : Fin (m + 1) → TangentSpace I x), φ.val x (v ∘ Fin.cast h) = mextDeriv β.val x v)
    (P : (n : ℕ) → SmoothForm I M ℝ n → Prop) (hβ : P (m + 1) (mextDerivₗ I m β)) : P n φ := by
  subst h
  suffices hφβ : φ = mextDerivₗ I m β from hφβ ▸ hβ
  refine Subtype.ext (funext fun x ↦ ?_)
  ext v
  simpa [Fin.cast_eq_self] using hφ x v

/-- A smooth form is the exterior derivative of a compactly supported form when, up to the
identification of degrees `n = m + 1`, it is the exterior derivative of a compactly supported
smooth `m`-form. -/
private theorem mem_exactCompactlySupportedForms_of_apply_eq {n m : ℕ} (h : n = m + 1)
    {φ : SmoothForm I M ℝ n} {β : SmoothForm I M ℝ m} (hβc : β ∈ compactlySupportedForms I M m)
    (hφ : ∀ x (v : Fin (m + 1) → TangentSpace I x), φ.val x (v ∘ Fin.cast h) = mextDeriv β.val x v)
        :
    φ ∈ exactCompactlySupportedForms I M n :=
  of_apply_eq_mextDeriv h β hφ (fun n φ ↦ φ ∈ exactCompactlySupportedForms I M n)
    (by rw [exactCompactlySupportedForms_succ]; exact Submodule.mem_map_of_mem hβc)

/-- The wedge of two closed smooth forms is closed. -/
theorem wedge_mem_closedForms {φ : SmoothForm I M ℝ k} {ψ : SmoothForm I M ℝ l}
    (hφ : φ ∈ closedForms I M k) (hψ : ψ ∈ closedForms I M l) :
    wedge φ ψ ∈ closedForms I M (k + l) := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero] at hφ hψ ⊢
  rw [mextDerivₗ_wedge, hφ, hψ]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- The wedge of a smooth form with a compactly supported smooth form is compactly supported. -/
theorem wedge_mem_compactlySupportedForms (φ : SmoothForm I M ℝ k) {ψ : SmoothForm I M ℝ l}
    (hψ : ψ ∈ compactlySupportedForms I M l) :
    wedge φ ψ ∈ compactlySupportedForms I M (k + l) := by
  rw [mem_compactlySupportedForms] at hψ ⊢
  rw [coe_wedge, RoughForm.wedge_def]
  exact hψ.of_isClosed_subset (_root_.isClosed_tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ) _)
    (RoughForm.tsupport_wedgeWith_subset_right _ φ.val ψ.val)

/-- The wedge of a closed smooth form with a compactly supported closed smooth form is
compactly supported and closed. -/
theorem wedge_mem_compactlySupportedClosedForms {φ : SmoothForm I M ℝ k}
    {ψ : SmoothForm I M ℝ l} (hφ : φ ∈ closedForms I M k)
    (hψ : ψ ∈ compactlySupportedClosedForms I M l) :
    wedge φ ψ ∈ compactlySupportedClosedForms I M (k + l) :=
  (mem_compactlySupportedClosedForms I).mpr
    ⟨wedge_mem_compactlySupportedForms φ ((mem_compactlySupportedClosedForms I).mp hψ).1,
      wedge_mem_closedForms hφ ((mem_compactlySupportedClosedForms I).mp hψ).2⟩

/-- The wedge of an exact smooth form with a compactly supported closed smooth form is the
exterior derivative of a compactly supported form. -/
theorem wedge_mem_exactCompactlySupportedForms_of_left_mem {φ : SmoothForm I M ℝ k}
    {ψ : SmoothForm I M ℝ l} (hφ : φ ∈ exactForms I M k)
    (hψ : ψ ∈ compactlySupportedClosedForms I M l) :
    wedge φ ψ ∈ exactCompactlySupportedForms I M (k + l) := by
  cases k with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ, LinearMap.map_zero₂]
    exact zero_mem _
  | succ k =>
    rw [exactForms_succ, LinearMap.mem_range] at hφ
    obtain ⟨α, rfl⟩ := hφ
    obtain ⟨hψc, hψ⟩ := (mem_compactlySupportedClosedForms I).mp hψ
    rw [mem_closedForms] at hψ
    -- `d (α ∧ ψ) = dα ∧ ψ` because `ψ` is closed, and `α ∧ ψ` is compactly supported.
    refine mem_exactCompactlySupportedForms_of_apply_eq (by omega)
      (wedge_mem_compactlySupportedForms α hψc) fun x v ↦ ?_
    have h := mextDeriv_wedge_apply α ψ x v
    rw [hψ] at h
    simpa [mextDerivₗ_apply] using h.symm

end SmoothForm

namespace deRhamCohomology

end deRhamCohomology

namespace compactlySupportedDeRhamCohomology

end compactlySupportedDeRhamCohomology

end TauCeti
