module

import ComplexGeometry.Manifold.Chart.IdentifiedModels
public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local inversion using the wedge of two component differentials
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] {g : X → Fin 2 → ℂ} {x : X}

omit [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] in
/-- The differential of each coordinate kills any vector in the kernel
of the full differential. -/
theorem mvfderiv_coord_eq_zero (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ g x)
    {v : TangentSpace 𝓘(ℂ,E) x} (hv : mfderiv 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) g x v = 0) (j : Fin 2) :
    mvfderiv 𝓘(ℂ,E) (fun y ↦ g y j) x v = 0 := by
  let p : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hp : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) p (g x) :=
    p.differentiable.differentiableAt.mdifferentiableAt
  change mvfderiv 𝓘(ℂ,E) (p ∘ g) x v = 0
  rw [mvfderiv_comp_apply x hp (h.mdifferentiableAt (by simp)),hv,map_zero]

theorem isLocalDiffeomorphAt_of_planeWedge (e : Basis (Fin 2) ℂ E)
    (h : ∀ᶠ y in 𝓝 x, ∀ j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun w ↦ g w j) y)
    (hw : planeWedge e (mvfderiv 𝓘(ℂ,E) (fun y ↦ g y 0) x).toLinearMap
      (mvfderiv 𝓘(ℂ,E) (fun y ↦ g y 1) x).toLinearMap ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ g x := by
  have hg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ g y :=
    h.mono fun _ hy ↦ contMDiffAt_pi_module_iff.mpr hy
  apply isLocalDiffeomorphAt_of_injective_mfderiv_models e.equivFun.symm hg
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  obtain ⟨w,hw'⟩ := planeArea_exists_ne_zero e hne
  apply mul_ne_zero hw hw'
  let p (j : Fin 2) : E →ₗ[ℂ] ℂ := (mvfderiv 𝓘(ℂ,E) (fun y ↦ g y j) x).toLinearMap
  refine (planeWedge_apply e (p 0) (p 1) v w).symm.trans ?_
  have hp (j) : p j v = 0 := mvfderiv_coord_eq_zero hg.self_of_nhds hv j
  rw [hp, hp, zero_mul, mul_zero, sub_zero]

end ComplexGeometry
