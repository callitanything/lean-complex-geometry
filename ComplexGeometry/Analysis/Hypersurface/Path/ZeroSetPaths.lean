module

public import ComplexGeometry.Analysis.Hypersurface.Path.HypersurfacePaths
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# Local paths on analytic zero sets
-/

public section

open Set Filter Topology
open scoped Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {f : E → F} {x : E}

/-- Analytic equations with finite-dimensional target have locally
path-connected zero sets, including at singular points. -/
theorem eventually_joinedIn_zero_set (ha : AnalyticAt ℂ f x) (hx : f x = 0)
    {V : Set E} (hv : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, f y = 0 → JoinedIn (V ∩ f ⁻¹' {0}) x y := by
  let ι := Fin (Module.finrank ℂ F)
  let e : F ≃L[ℂ] (ι → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let G (i : ι) (z : E) := e (f z) i
  have hG (i) : AnalyticAt ℂ (G i) x := by
    let L : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (L.analyticAt _).comp ((e.toContinuousLinearMap.analyticAt _).comp ha)
  filter_upwards [hasVanishingPathsAt hG V hv] with y hy he
  obtain ⟨γ,hγ,h⟩ := hy
  refine ⟨γ, fun t ↦ ⟨hγ t, ?_⟩⟩
  change f (γ t) = 0
  by_cases ht : t = 0
  · rwa [ht, γ.source]
  apply e.injective
  funext i
  rw [map_zero]
  exact (h t ht i).mpr (by simp [G,he])

/-- A path-component neighborhood criterion stated in the ambient
topology, so that it can be applied in charts. -/
theorem locallyPathConnectedSpace_of_eventually_joinedIn
    {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, y ∈ S → JoinedIn (V ∩ S) x y) :
    LocallyPathConnectedSpace S := by
  constructor
  intro x
  apply Filter.hasBasis_self.mpr
  intro U hu
  rw [IsInducing.subtypeVal.nhds_eq_comap] at hu
  obtain ⟨V,hv,hsub⟩ := mem_comap.mp hu
  let W := pathComponentIn (V ∩ S) x.val
  have hw : IsPathConnected W := isPathConnected_pathComponentIn
    ⟨mem_of_mem_nhds hv,x.property⟩
  refine ⟨Subtype.val ⁻¹' W, ?_, IsInducing.subtypeVal.isPathConnected_iff.mpr ?_, ?_⟩
  · filter_upwards [continuous_subtypeVal.continuousAt.eventually
      (h x.val x.property V hv)] with y hy
    exact hy y.property
  · rwa [Subtype.image_preimage_val, inter_eq_self_of_subset_right
      (show W ⊆ S from pathComponentIn_subset.trans inter_subset_right)]
  exact fun _ hy ↦ hsub (show _ ∈ V from (pathComponentIn_subset hy).1)

theorem locallyPathConnectedSpace_zero_set
    (ha : ∀ x, f x = 0 → AnalyticAt ℂ f x) :
    LocallyPathConnectedSpace {x | f x = 0} :=
  locallyPathConnectedSpace_of_eventually_joinedIn
    (fun _ hx _ hv ↦ eventually_joinedIn_zero_set (ha _ hx) hx hv)

end ComplexGeometry
