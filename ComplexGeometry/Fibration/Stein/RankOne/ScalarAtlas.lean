module

import ComplexGeometry.Fibration.Stein.RankOne.ProperSlice
import ComplexGeometry.Fibration.Stein.RankOne.ComponentEquality
import ComplexGeometry.Fibration.Stein.RankOne.NestedCoordinate
public import ComplexGeometry.Fibration.Stein.CurveQuotientChart
public import ComplexGeometry.Fibration.Stein.RankOne.ScalarSlice
public import ComplexGeometry.Topology.Map.Components.FiberComponentSpace
import ComplexGeometry.Fibration.Stein.ComponentCoordinate
import ComplexGeometry.Fibration.Stein.CurveQuotientAtlas
import ComplexGeometry.Fibration.Stein.RankOne.ScalarFiber
import ComplexGeometry.Topology.Map.Components.ProperFiberComponent
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The complex curve of connected components from scalar slices
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.FiberComponentSpace

open Module Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [TopologicalSpace B] [T3Space B]
  {p : X → B} (hp : Continuous p)
  (hs : ∀ x : X, ∃ D : ScalarSlice E p, x ∈ D.domain)

include hp hs

theorem exists_chart_of_scalar_slices (z : FiberComponentSpace p) :
    ∃ a : OpenPartialHomeomorph (FiberComponentSpace p) ℂ, z ∈ a.source ∧
      IsCurveQuotientChart E (project p) a := by
  obtain ⟨x,rfl⟩ := surjective_project p z
  obtain ⟨D,hx⟩ := hs x
  obtain ⟨W,i,V,q,hxW,hW,he,hq,ho,hpr⟩ :=
    D.exists_proper_slice hp.isProperMap ⟨x,hx⟩
  obtain ⟨Z,hxZ,hZ,F,hF,hoF,_,heF⟩ :=
    exists_component_coordinate hq hpr ho (⟨x,hxW⟩ : W)
  exact exists_quotient_chart_of_slice hW (D.project_eq_iff_slice i hW he)
    hxZ hZ hF hoF heF

/-- The same quotient carries a Hausdorff topology and a complex curve
atlas. Its projection is open and holomorphic, even over critical values. -/
theorem exists_atlas_of_scalar_slices :
    T2Space (FiberComponentSpace p) ∧ IsOpenMap (project p) ∧
      ∃ _ : ChartedSpace ℂ (FiberComponentSpace p),
        IsManifold 𝓘(ℂ) ∞ (FiberComponentSpace p) ∧
        ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (project p) := by
  have h := exists_chart_of_scalar_slices hp hs
  refine ⟨t2Space hp.isProperMap ?_,isOpenMap_of_curve_quotient_charts h,
    exists_atlas_of_curve_quotient_charts h (surjective_project p) (continuous_project p)⟩
  intro b
  by_cases hb : b ∈ range p
  · obtain ⟨x,rfl⟩ := hb
    obtain ⟨A,hx⟩ := hs x
    exact A.locallyConnectedSpace ⟨x,hx⟩
  · have : IsEmpty ↥(p ⁻¹' {b}) := ⟨fun x ↦ hb ⟨x.val,x.property⟩⟩
    infer_instance

end ComplexGeometry.FiberComponentSpace
