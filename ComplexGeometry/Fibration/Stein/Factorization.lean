module

import ComplexGeometry.Fibration.Stein.FiberComponentAtlas
import ComplexGeometry.Topology.Map.Components.FiberComponentCount
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Topology.Excision.ProperCollapse
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Fibration.Stein.ComponentCoordinate
import ComplexGeometry.Topology.Map.Components.ProperFiberComponent

/-!
# Stein factorization for proper holomorphic maps onto a curve
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open FiberComponentSpace

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)

include hp hpr hs in
/-- A proper holomorphic surjection from a connected Hausdorff complex manifold to a complex
curve factors through a curve. The first map has connected fibers. The second is proper with
finite fibers, whose cardinalities count the components of the original fibers. The model and
spaces are in `Type` as in the fiber-component atlas construction. -/
theorem exists_stein_factorization_curve :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (_ : IsManifold 𝓘(ℂ) ∞ C)
      (_ : T2Space C) (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C) (r : C → B),
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ q = p ∧
      Surjective q ∧ Surjective r ∧ IsProperMap q ∧ IsProperMap r ∧
      (∀ c, IsConnected (q ⁻¹' {c})) ∧ (∀ b, (r ⁻¹' {b}).Finite) ∧
      ∀ b, Nat.card ↥(r ⁻¹' {b}) = Nat.card (ConnectedComponents ↥(p ⁻¹' {b})) := by
  let : T2Space B := t2Space_of_proper_surjective hpr hs
  let : Nonempty B := ⟨p (Classical.choice inferInstance)⟩
  let := infinite_curve B
  have ho := isOpenMap_of_surjective_to_curve hp hs
  obtain ⟨c,hm,hq,hr⟩ := exists_curve_atlas hp hpr ho
  have hl := locallyConnectedSpace_fiber hp
  have hsurj := surjective_base p hs
  refine ⟨FiberComponentSpace p,inferInstance,c,hm,t2Space hpr hl,inferInstance,
    hsurj.nontrivial,project p,base p,hq,hr,rfl,surjective_project p,hsurj,
    isProperMap_project hpr hl,isProperMap_base hpr,isConnected_fiber_project p,
    fun b ↦ ?_,card_fiber_base p⟩
  have := hl b
  exact finite_fiber_base p b hpr

end ComplexGeometry
