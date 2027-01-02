module

import ComplexGeometry.Surface.EllipticBundle.LiftPeriods
import ComplexGeometry.Surface.Kodaira.Shear.ShearedBundle
import ComplexGeometry.Topology.Covering.Lift.LiftTower
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Manifold.Covering.FiniteCover
public import ComplexGeometry.Manifold.Canonical.Descent.CoverCoordinate
public import ComplexGeometry.Surface.EllipticBundle.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Connected finite covers of elliptic bundles over elliptic curves

The base and fiber periods on a lifted universal cover are sublattices.
The local shears for the original bundle also give local coordinates for
the lift. The resulting bundle on the cover can have a different base
and typical fiber.
-/

public section

open Function Filter Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y] {π : X → Y}

theorem IsCoverCoordinate.lift {D : Type*} [TopologicalSpace D] {e : D ≃ E}
    {p : D → Y} {q : D → X} {x : D} (hp : IsCoverCoordinate p e x)
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) (hq : Continuous q)
    (he : π ∘ q = p) : IsCoverCoordinate q e x := by
  filter_upwards [hp] with z hz
  refine ⟨hz.1, hz.2.1, isLocalDiffeomorphAt_of_lift (hπ _) hz.2.2
    (hq.continuousAt.comp hz.2.1) (EventuallyEq.of_eq ?_)⟩
  rw [← comp_assoc, he]

variable [T2Space Y] [ConnectedSpace X]

theorem HasEllipticBundle.of_finite_cover (h : HasEllipticBundle E Y)
    (hE : finrank ℂ E = 2) (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (hc : IsCoveringMap π) (hf : ∀ y, Finite {x // π x = y}) :
    HasEllipticBundle E X := by
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  obtain ⟨B, F, _, _, _, _, f, hF⟩ := h
  obtain ⟨t⟩ := hF.nonempty_ellipticCoordinates
  obtain ⟨q, hq, he⟩ := exists_quotient_lift_of_covering t.quotient.isCoveringMap t.surjective hc
  have hp : IsQuotientCoveringMap (π ∘ q) (deck (π ∘ q)) := by rw [he]; exact t.quotient
  have ha : TranslatesBase (π ∘ q) := by rw [he]; exact t.translatesBase
  have hB : ∃ _ : DiscreteTopology (horizontalPeriods (π ∘ q)),
      IsZLattice ℝ (horizontalPeriods (π ∘ q)) := by
    rw [he, t.horizontalPeriods_eq]
    exact ⟨inferInstance, inferInstance⟩
  have hv : ∃ _ : DiscreteTopology (fiberPeriods (π ∘ q)),
      IsZLattice ℝ (fiberPeriods (π ∘ q)) := by
    rw [he, t.fiberPeriods_eq]
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := hB
  obtain ⟨_, _⟩ := hv
  obtain ⟨_, _⟩ := ha.lift_horizontalPeriods hq hp hc hf
  obtain ⟨_, _⟩ := ha.lift_fiberPeriods hq hp hc hf
  apply hasEllipticBundle_of_sheared_periods (horizontalPeriods q) (fiberPeriods q) hq.surjective
    j _ (ha.of_comp.sub_mem_horizontalPeriods hq) (fun _ h ↦ h) (ha.of_comp.vertical_eq_iff hq)
  intro u
  obtain ⟨b, hb⟩ := t.exists_shear_near_fiber j u
  exact ⟨b, hb.mono (fun _ hz w ↦ (hz w).lift hπ hq.continuous he)⟩

variable [PreconnectedSpace Y] [T2Space X] [CompactSpace X]

theorem HasEllipticBundle.of_compact_localDiffeomorph (h : HasEllipticBundle E Y)
    (hE : finrank ℂ E = 2) (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    HasEllipticBundle E X := by
  obtain ⟨hc, hf⟩ := finiteCovering_of_compact_localDiffeomorph hπ
  exact h.of_finite_cover hE hπ hc hf

end ComplexGeometry
