module

import ComplexGeometry.Manifold.Flow.Global.RegularFiberFlow
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import ComplexGeometry.Manifold.Flow.Global.OrbitLattice
import ComplexGeometry.Manifold.Flow.Global.TransitiveFiberFlow

/-!
# A complete velocity on a compact curve and its group of returns
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {V : B → ℂ}

/-- The zero-dimensional base makes the whole curve one regular fiber. -/
theorem exists_lattice_trajectory (hv : ∀ y, IsHolomorphicVectorFieldAt V y)
    (hn : ∀ y, V y ≠ 0) (b : B) :
    ∃ γ : ℂ → B, γ 0 = b ∧ IsHolomorphicTrajectory V γ ∧
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ γ ∧ Surjective γ ∧
      (∃ _ : DiscreteTopology (translationPeriods γ), IsZLattice ℝ (translationPeriods γ)) ∧
        ∀ s t, γ s = γ t ↔ s - t ∈ translationPeriods γ := by
  let D := Fin 0 → ℂ
  let p : B → D := fun _ ↦ 0
  let e : ℂ ≃ₗ[ℂ] ℂ × D := (LinearEquiv.prodUnique (R := ℂ) (M := ℂ) (M₂ := D)).symm
  have hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,D) ∞ p := contMDiff_const
  have hd (y : B) : Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ,D) p y) :=
    fun w ↦ ⟨0,Subsingleton.elim (_ : D) w⟩
  obtain ⟨F,hF⟩ := exists_entire_flow_of_regular e hp hp.continuous.isProperMap isOpen_univ
    (fun y _ ↦ hd y) (fun y _ ↦ hv y) (fun _ _ ↦ Subsingleton.elim _ _) (fun y _ ↦ hn y)
  let A := regularFiberAtlas e hp 0 (fun y _ ↦ hd y)
  have he : p ⁻¹' {(0 : D)} = univ := Set.eq_univ_of_forall fun _ ↦ rfl
  let : CompactSpace ↥(p ⁻¹' {(0 : D)}) := isCompact_iff_compactSpace.mp (he ▸ isCompact_univ)
  have hc : IsPreconnected (p ⁻¹' {(0 : D)}) := he ▸ isPreconnected_univ
  have h (y : B) (_ : p y = 0) := hn y
  have hb : p b ∈ (univ : Set D) := mem_univ _
  let γ := fun t ↦ F t b
  have hγ : IsHolomorphicTrajectory V γ := hF.trajectory hb
  refine ⟨γ,hF.initial hb,hγ,isLocalDiffeomorph_of_injective_mfderiv hγ.holomorphic
    (fun z ↦ IsEntireFiberFlow.injective_trajectory (E := ℂ) (t := z) hγ (hn (γ z))),?_,?_,?_⟩
  · exact fun y ↦ hF.transitive hb A h hc (x := b) (y := y) rfl rfl
  · let hL : DiscreteTopology (translationPeriods γ) := hF.discrete_periods hb A h (x := b) rfl
    exact ⟨hL,hF.isZLattice_periods hb A h hc (x := b) rfl⟩
  exact fun s t ↦ (hF.sub_mem_periods_iff hb).symm

end ComplexGeometry
