module

import ComplexGeometry.Manifold.OneForm.Period.PeriodSlice
import ComplexGeometry.Fibration.Stein.RankOne.ScalarAtlas
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
import ComplexGeometry.Manifold.OneForm.Period.LocalLift
import ComplexGeometry.Torus.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactness.Paracompact

/-!
# Factor the period map through a compact curve with connected fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LatticePrimitives

open Module TauCeti

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {i : J} (hi : D.forms i ≠ 0)
  (hc : ∀ j x v w, (D.forms i).val x v * (D.forms j).val x w =
    (D.forms i).val x w * (D.forms j).val x v)

include hi in
omit [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem exists_ne_periodMap : ∃ x y, D.periodMap x ≠ D.periodMap y := by
  by_contra! h
  apply hi
  apply Subtype.ext
  funext x
  let v : X → J → ℂ := fun _ ↦ D.lift x x
  have he : ∀ᶠ y in 𝓝 x, translationProjection L (v y) = D.periodMap y :=
    Eventually.of_forall (h x)
  exact (D.differential_coord (v := v) continuousAt_const he i).trans (mvfderiv_const _)

open FiberComponentSpace

include e hi hc in
theorem exists_period_curve [IsZLattice ℝ L] :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      ∃ r : C → AddAction.orbitRel.Quotient L (J → ℂ), Continuous r ∧ r ∘ q = D.periodMap := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let := FiniteDimensional.proper ℂ (J → ℂ)
  let := compactSpace_complexTorus L
  obtain ⟨ht,ho,c,hm,hq⟩ :=
    exists_atlas_of_scalar_slices D.continuous_periodMap (D.exists_scalarSlice e hi hc)
  obtain ⟨x,y,hxy⟩ := D.exists_ne_periodMap hi
  have hn : Nontrivial (FiberComponentSpace D.periodMap) :=
    ⟨project _ x,project _ y,fun h ↦ hxy (congrArg (base D.periodMap) h)⟩
  exact ⟨FiberComponentSpace D.periodMap,inferInstance,c,hm,ht,inferInstance,inferInstance,
    hn,project _,hq,surjective_project _,ho,isConnected_fiber_project _,base _,
    continuous_base _ D.continuous_periodMap,rfl⟩

end ComplexGeometry.LatticePrimitives
