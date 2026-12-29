/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Wedge/Smooth/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Bundle
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Regularity of wedge products of differential forms

The paired wedge of two fixed-coefficient forms of class `C^n` is again of class `C^n`, for
every continuous bilinear pairing of the coefficient spaces. These results specialize the
bundle-valued smooth wedge to trivial coefficient bundles and a constant pairing. The constant
pairing defines a smooth section of the bundle of bilinear maps.

The relative statements use no derivative, so they hold within arbitrary subsets and at
boundary and corner points. In particular smooth forms are closed under the paired wedge, and
`TauCeti.SmoothForm.wedgeWith` and `TauCeti.SmoothForm.wedge` specialize
`TauCeti.SmoothBundleForm.wedgeWith` (and thus `ContMDiffSection.wedgeWith` and
`ContMDiffSection.wedge`, with conversion lemmas `wedgeWith_toContMDiffSection` and
`wedge_toContMDiffSection`); these supply the product on de Rham cohomology.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  [IsManifold I 1 M] {k l : ℕ} {n : WithTop ℕ∞} {s : Set M} {x : M}

/-- The paired wedge of two fixed-coefficient forms of class `C^n` is of class `C^n`. -/
theorem IsSmoothForm.wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {φ : RoughForm I M F₁ k}
    {ψ : RoughForm I M F₂ l} (hφ : IsSmoothForm I n φ) (hψ : IsSmoothForm I n ψ) :
    IsSmoothForm I n (φ.wedgeWith μ ψ) := by
  rw [isSmoothForm_def] at hφ hψ ⊢
  simpa only [isSmoothBundleForm_def, bundleWedgeWith_trivial] using
    IsSmoothBundleForm.bundleWedgeWith (fun _ ↦ μ.continuous₂) (contMDiff_const_bundlePairing μ)
      ((isSmoothBundleForm_def n φ).mpr hφ) ((isSmoothBundleForm_def n ψ).mpr hψ)

/-- The real wedge of two real-valued forms of class `C^n` is of class `C^n`. -/
theorem IsSmoothForm.wedge {φ : RoughForm I M ℝ k} {ψ : RoughForm I M ℝ l}
    (hφ : IsSmoothForm I n φ) (hψ : IsSmoothForm I n ψ) : IsSmoothForm I n (φ.wedge ψ) := by
  rw [RoughForm.wedge_def]
  exact hφ.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) hψ

namespace SmoothForm

/-- The paired wedge of smooth fixed-coefficient forms, as a bilinear map, obtained by specializing
`SmoothBundleForm.wedgeWith` to the constant pairing `μ`. -/
def wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    SmoothForm I M F₁ k →ₗ[ℝ] SmoothForm I M F₂ l →ₗ[ℝ] SmoothForm I M F₃ (k + l) :=
  SmoothBundleForm.wedgeWith (fun _ ↦ μ) (fun _ ↦ μ.continuous₂) (contMDiff_const_bundlePairing μ)

/-- The underlying rough form of the smooth paired wedge is the rough paired wedge. -/
@[simp]
theorem coe_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) :
    (wedgeWith μ φ ψ : RoughForm I M F₃ (k + l)) =
      RoughForm.wedgeWith μ (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) := by
  rw [wedgeWith, SmoothBundleForm.coe_wedgeWith, bundleWedgeWith_trivial]

/-- The real wedge of smooth real-valued forms, as a bilinear map. -/
def wedge : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l →ₗ[ℝ] SmoothForm I M ℝ (k + l) :=
  wedgeWith (ContinuousLinearMap.mul ℝ ℝ)

/-- The smooth real wedge specializes the paired wedge to multiplication. -/
theorem wedge_def (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    wedge φ ψ = wedgeWith (ContinuousLinearMap.mul ℝ ℝ) φ ψ := by
  rw [wedge]

/-- The underlying rough form of the smooth real wedge is the rough real wedge. -/
@[simp]
theorem coe_wedge (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    (wedge φ ψ : RoughForm I M ℝ (k + l)) =
      RoughForm.wedge (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) := by
  rw [wedge, coe_wedgeWith, RoughForm.wedge_def]

/-- Wedging a smooth real-valued form with a degree-zero form multiplies its value by the
function value. -/
@[simp]
theorem wedge_apply_zero_right (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ 0)
    (x : M) (v : Fin k → TangentSpace I x) :
    (wedge φ ψ).val x v = φ.val x v * ψ.val x 0 := by
  rw [coe_wedge, RoughForm.wedge_apply_zero_right]

/-- At each point `x`, wedging a smooth real-valued `k`-form on the right with a smooth zero-form
scales its fibrewise alternating form by `ψ.1 x 0`. -/
theorem wedge_zero_right_apply_eq_smul (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ 0)
    (x : M) :
    (wedge φ ψ).val x = ψ.val x 0 • φ.val x := by
  ext v
  rw [wedge_apply_zero_right, _root_.smul_apply, smul_eq_mul, mul_comm]

/-- The smooth real-valued wedge of two one-forms evaluates as a determinant. -/
theorem wedge_apply_one_one (φ : SmoothForm I M ℝ 1) (ψ : SmoothForm I M ℝ 1) (x : M)
    (v w : TangentSpace I x) :
    (wedge φ ψ).val x ![v, w] =
      φ.val x ![v] * ψ.val x ![w] - φ.val x ![w] * ψ.val x ![v] := by
  rw [coe_wedge, RoughForm.wedge_apply_one_one]

/-- Real-valued smooth forms commute with the usual graded sign. -/
theorem wedge_comm (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    (wedge φ ψ).val x v =
      (-1 : ℝ) ^ (k * l) • (wedge ψ φ).val x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simpa only [wedge, coe_wedgeWith, RoughForm.wedge_def] using
    RoughForm.wedge_comm (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) x v

/-- Real-valued smooth forms of the same even degree commute. -/
theorem wedge_comm_of_even (hk : Even k) (φ ψ : SmoothForm I M ℝ k) :
    wedge φ ψ = wedge ψ φ := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [wedge_comm, (hk.mul_right k).neg_one_pow, one_smul, Fin.cast_refl, Function.comp_id]
/-- Bundled graded commutativity of the smooth real-valued wedge: `φ ∧ ψ` equals `(-1) ^ (k * l)`
times the degree transport of `ψ ∧ φ`. -/
theorem wedge_eq_smul_cast_wedge_comm (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    wedge φ ψ = (-1 : ℝ) ^ (k * l) •
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm l k) (wedge ψ φ) := by
  apply Subtype.ext
  funext x
  ext v
  rw [wedge_comm, Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply,
    cast_apply]

end SmoothForm

end TauCeti
