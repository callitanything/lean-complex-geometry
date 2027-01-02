module

import ComplexGeometry.AnalyticSet.Complement.AnalyticSetPaths
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Manifold.Topology.SimplyConnectedOpen
import ComplexGeometry.Topology.Covering.Components.ProjectedLoops
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection
import ComplexGeometry.Topology.Map.Connected.DenseFibers

/-!
# Paths and first homology for proper maps to curves

Local paths on the singular fibers and discreteness of critical values
allow the dense-fiber arguments without second countability.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u v

variable {E : Type*} {X : Type u} {B : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] [T2Space B] [Nontrivial B]
  (hs : Surjective p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include hp hs hconn

/-- Path connectivity includes the underlying spaces of all singular fibers. -/
theorem isPathConnected_fiber_curve [T2Space X] (hpr : IsProperMap p) (b : B) :
    IsPathConnected (p ⁻¹' {b}) := by
  have hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})} :=
    (dense_regularValues_curve_of_isClosedMap hp hpr.isClosedMap).mono fun b hb ↦ hconn b hb
  have hc : IsConnected (p ⁻¹' {b}) := by
    obtain ⟨x,hx⟩ := hs b
    exact ⟨⟨x,hx⟩,isPreconnected_fiber_of_dense hpr (isOpenMap_of_surjective_to_curve hp hs) hd b⟩
  have := isConnected_iff_connectedSpace.mp hc
  have := locallyPathConnectedSpace_fiber_curve hp b
  exact isPathConnected_iff_pathConnectedSpace.mpr PathConnectedSpace.of_locallyPathConnectedSpace

theorem surjective_fundamentalGroup_map_curve_of_isClosedMap (hc : IsClosedMap p) (x : X) :
    Surjective (FundamentalGroup.map (⟨p,hp.continuous⟩ : C(X,B)) x) := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  have hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})} :=
    (dense_regularValues_curve_of_isClosedMap hp hc).mono fun b hb ↦ hconn b hb
  exact surjective_fundamentalGroup_map_of_dense_fibers hp.continuous
    (isOpenMap_of_surjective_to_curve hp hs) hs hd (exists_simplyConnected_open_of_real_model ℂ) x

omit hp hs hconn [PreconnectedSpace X] in
theorem surjective_firstHomology_map_curve_of_isClosedMap {Y : Type u}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [Nontrivial Y]
    [ConnectedSpace X] {f : X → Y} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (hs : Surjective f)
    (hconn : ∀ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f x)) →
      IsPreconnected (f ⁻¹' {b})) (hc : IsClosedMap f) :
    Surjective (FirstHomology.map (⟨f,hf.continuous⟩ : C(X,Y))) := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace Y := hs.pathConnectedSpace hf.continuous
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact surjective_firstHomology_map_of_fundamentalGroup
    (surjective_fundamentalGroup_map_curve_of_isClosedMap hf hs hconn hc x)

end ComplexGeometry
