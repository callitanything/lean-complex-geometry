module

import ComplexGeometry.Manifold.OneForm.Holomorphic.Differential
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentials of primitives with locally constant differences
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {J : Type} {U : X → Opens X} {g : X → X → J → ℂ}

/-- The differences need only be locally constant. Their values may lie
in a dense subgroup of the space of periods. -/
theorem exists_differential_of_constant_differences (hU : ∀ i, i ∈ U i)
    (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x)
    (hl : ∀ i k x, x ∈ U i → x ∈ U k →
      ∀ᶠ y in 𝓝 x, g k y - g i y = g k x - g i x) :
    ∃ α : J → holomorphicOneForms E X, ∀ i j x, x ∈ U i →
      (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x := by
  let a := fun (j : J) (x : X) ↦ mvfderiv 𝓘(ℂ,E) (fun y ↦ g x y j) x
  have he (i : X) (j : J) (x : X) (h : x ∈ U i) : a j x =
      mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x := by
    let u : X → ℂ := fun y ↦ g x y j
    let v : X → ℂ := fun y ↦ g i y j
    have hf : (u - v) =ᶠ[𝓝 x] fun _ ↦ u x - v x :=
      (hl i x x h (hU x)).mono fun _ e ↦ congrFun e j
    have hd : mvfderiv 𝓘(ℂ,E) (u - v) x = mvfderiv 𝓘(ℂ,E) (fun _ ↦ u x - v x) x :=
      hf.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))
    rw [mvfderiv_sub (hg x j x (hU x) |>.mdifferentiableAt (by simp))
      (hg i j x h |>.mdifferentiableAt (by simp)), mvfderiv_const] at hd
    exact sub_eq_zero.mp hd
  have ha (j : J) : a j ∈ holomorphicOneForms E X := by
    refine holomorphicOneForms.of_local_primitive fun x ↦ ⟨_,hg x j x (hU x),?_⟩
    filter_upwards [(U x).isOpen.eventually_mem (hU x)] with y hy using he x j y hy
  exact ⟨fun j ↦ ⟨a j,ha j⟩,he⟩

end ComplexGeometry
