module

import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import ComplexGeometry.AnalyticSet.Equation.RegularEquation
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice

/-!
# Local invariance of slices and regular equations
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace D Y]
  {S : Set X} {T : Set Y} {f : X → ℂ} {φ : Y → X} {x : X} {y : Y}

theorem exists_partial_of_isLocalDiffeomorphAt
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ φ y) :
    ∃ d : PartialDiffeomorph 𝓘(ℂ,D) 𝓘(ℂ,E) Y X ∞,
      y ∈ d.source ∧ φ =ᶠ[𝓝 y] d := by
  refine ⟨h.localInverse.symm,h.localInverse_mem_target,?_⟩
  filter_upwards [h.localInverse.open_target.mem_nhds h.localInverse_mem_target,
    h.contMDiffAt.continuousAt.eventually
      (h.localInverse.open_source.mem_nhds h.localInverse_mem_source)] with w hw hw'
  have he := h.localInverse.left_inv hw'
  rw [h.localInverse_left_inv hw] at he
  exact he.symm

theorem eventually_isLocalDiffeomorphAt
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ φ y) :
    ∀ᶠ z in 𝓝 y, IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ φ z := by
  obtain ⟨d,hd,he⟩ := exists_partial_of_isLocalDiffeomorphAt h
  filter_upwards [d.open_source.mem_nhds hd,eventually_eventually_nhds.mpr he.symm] with z hz hh
  exact localDiffeomorphAt_congr_models (d.isLocalDiffeomorphAt _ _ _ hz) hh

theorem IsHolomorphicSliceAt.eventually (h : IsHolomorphicSliceAt F ℂ E S x) :
    ∀ᶠ z in 𝓝 x, IsHolomorphicSliceAt F ℂ E S z := by
  obtain ⟨c,hc,he⟩ := h
  filter_upwards [c.open_source.mem_nhds hc,eventually_eventually_nhds.mpr he] with z hz he'
  exact ⟨c,hz,he'⟩

theorem IsHolomorphicSliceAt.comap (h : IsHolomorphicSliceAt F ℂ E S (φ y))
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ φ y)
    (he : ∀ᶠ z in 𝓝 y, z ∈ T ↔ φ z ∈ S) :
    IsHolomorphicSliceAt F ℂ D T y := by
  obtain ⟨c,hc,hz⟩ := h
  have hh := hφ.contMDiffAt.continuousAt.eventually hz
  obtain ⟨d,hd,hdφ⟩ := exists_partial_of_isLocalDiffeomorphAt hφ
  refine ⟨d.trans c,⟨hd,show d y ∈ c.source from hdφ.eq_of_nhds ▸ hc⟩,?_⟩
  filter_upwards [hdφ,he,hh] with z hzd hze hzs
  change z ∈ T ↔ (c (d z)).2 = 0
  rw [← hzd]
  exact hze.trans hzs

theorem IsRegularEquationAt.comap [IsManifold 𝓘(ℂ,E) ∞ X]
    [IsManifold 𝓘(ℂ,D) ∞ Y] (h : IsRegularEquationAt E S f (φ y))
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ φ y)
    (he : ∀ᶠ z in 𝓝 y, z ∈ T ↔ φ z ∈ S) :
    IsRegularEquationAt D T (f ∘ φ) y := by
  refine ⟨h.regular.comp _ hφ.contMDiffAt,?_,fun hz ↦ ?_⟩
  · filter_upwards [he,hφ.contMDiffAt.continuousAt.eventually h.eq_zero] with z h₁ h₂
    exact h₂.trans h₁.symm
  · rw [mfderiv_comp _ (h.regular.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp))]
    exact (h.surjective hz).comp (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective

theorem isRegularEquationAt_fst (p : ℂ × ℂ) :
    IsRegularEquationAt (ℂ × ℂ) {z : ℂ × ℂ | z.1 = 0} Prod.fst p := by
  let L := ContinuousLinearMap.fst ℂ ℂ ℂ
  refine ⟨contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst,Eventually.of_forall fun _ ↦ Iff.rfl,?_⟩
  intro _
  change Surjective (mfderiv 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) L p)
  rw [mfderiv_eq_fderiv,L.fderiv]
  exact fun z ↦ ⟨(z,0),rfl⟩

end ComplexGeometry
