module

import ComplexGeometry.Manifold.OneForm.Holomorphic.Identity
import ComplexGeometry.Fibration.Curve.CurveOpenMap
import ComplexGeometry.Manifold.Open.OpenDifferential
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Scalar primitives of a nonzero holomorphic form on an open subset
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : Opens X} {f : X → ℂ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem modelDifferential_scalar_restrict {x : U}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x.val) (v : E) :
    modelDifferential E ℂ (fun y : U ↦ f y.val) x v = mvfderiv 𝓘(ℂ,E) f x.val v := by
  have hd := mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := U) (n := ∞) x).mdifferentiableAt (by simp))
  have h := DFunLike.congr_fun hd v
  change _ = modelDifferential E ℂ f x.val (modelDifferential E E (Subtype.val : U → X) x v) at h
  rw [modelDifferential_openVal] at h
  exact h

/-- There is no connectedness requirement on the open domain. -/
theorem isOpenMap_of_local_primitive [PreconnectedSpace X]
    {α : holomorphicOneForms E X} (hα : α ≠ 0)
    (hf : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : ∀ x ∈ U, α.val x = mvfderiv 𝓘(ℂ,E) f x) :
    IsOpenMap (fun y : U ↦ f y.val) := by
  let := ChartedSpace.locallyConnectedSpace E X
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨V,hVS,hV,hxV,hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x.val _
      ((U.isOpenEmbedding'.isOpenMap _ hS).mem_nhds (mem_image_of_mem _ hx))
  let W : Opens X := ⟨V,hV⟩
  have hWU : W ≤ U := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := hVS hy
    exact z.property
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  let a : W → ℂ := fun y ↦ f y.val
  have ha : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ a := fun y ↦
    contMDiffAt_subtype_iff.mpr (hf y (hWU y.property))
  have hn : ∃ u v : W, a u ≠ a v := by
    by_contra! h
    have he : f =ᶠ[𝓝 x.val] fun _ ↦ f x.val := by
      filter_upwards [hV.mem_nhds hxV] with y hy using h ⟨y,hy⟩ ⟨x,hxV⟩
    apply hα
    apply holomorphicOneForms.eq_zero_of_eventuallyEq (x := x.val)
    filter_upwards [U.isOpen.mem_nhds x.property,he.eventuallyEq_nhds] with y hy hy'
    rw [hd y hy]
    exact (show mvfderiv 𝓘(ℂ,E) f y = mvfderiv 𝓘(ℂ,E) (fun _ ↦ f x.val) y from
      hy'.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))).trans (mvfderiv_const _)
  have ho := (isOpenMap_of_nonconstant_to_curve ha hn).isOpen_range
  apply mem_of_superset (ho.mem_nhds (mem_range_self (⟨x,hxV⟩ : W)))
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,hz,he⟩ := hVS y.property
  exact ⟨z,hz,congrArg f he⟩

end ComplexGeometry
