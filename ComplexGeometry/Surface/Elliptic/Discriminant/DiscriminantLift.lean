module

import ComplexGeometry.Manifold.Flow.Period.PeriodLift
public import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant
import ComplexGeometry.Manifold.Flow.Global.RegularFiberFlow
import ComplexGeometry.Manifold.Flow.Period.RegularFlowDiscriminant
import ComplexGeometry.Surface.Elliptic.Flow.VerticalFieldChange

/-!
# Testing a discriminant on a regular family mapping to the surface
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)
  {i : B}

variable {Y C : Type} [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {q : Y → X} {u : Y → C} {W : Y → E}

/-- On a dense set the lifted field has precisely the original periods.
Continuity of the discriminants then suffices at the remaining points.
The map need not be injective on those fibers. -/
theorem discriminant_ne_zero_of_lift
    (hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ u) (hpr : IsProperMap u)
    (hd : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) u y))
    (hc : ∀ c, IsPreconnected (u ⁻¹' {c}))
    (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ q)
    (hi : ∀ y, p (q y) ∈ D.R.domain i)
    (hv : ∀ y, IsHolomorphicVectorFieldAt W y) (hn : ∀ y, W y ≠ 0)
    (ht : ∀ y, modelDifferential E ℂ u y (W y) = 0)
    (hr : ∀ y, modelDifferential E E q y (W y) =
      verticalField f.holomorphic f.surjective D.R D.U D.correction D.e i (q y))
    {A : Set Y} (hA : Dense A)
    (ha : ∀ y ∈ A, p (q y) ∈ verticalFlowDomain f.holomorphic D.R D.e i ∧
      InjOn q (u ⁻¹' {u y}))
    (y : Y) : D.discriminant.val (p (q y)) ≠ 0 := by
  obtain ⟨G,hG⟩ := exists_entire_flow_of_regular D.e hu hpr isOpen_univ
    (fun y _ ↦ hd y) (fun y _ ↦ hv y) (fun y _ ↦ ht y) (fun y _ ↦ hn y)
  have hg := hG.regular_discriminant D.e hu (fun y _ ↦ hd y) (fun y _ ↦ hn y)
    (fun c _ ↦ hc c) isOpen_univ hpr (mem_univ (u y)) (mem_range_self y)
  let d := (D.R.power (-12)).coeff D.discriminant.val i
  have hcont : ContinuousAt d (p (q y)) :=
    ((D.discriminant.property i (p (q y)) (hi y)).contMDiffAt
      ((D.R.domain i).isOpen.mem_nhds (hi y))).continuousAt
  have he : d (p (q y)) =
      periodDiscriminant (latticeSum (timePeriods u G (u y)) 4)
        (latticeSum (timePeriods u G (u y)) 6) := by
    refine tendsto_nhds_unique_of_frequently_eq
      (hcont.tendsto.comp ((f.holomorphic.comp hq) y).continuousAt.tendsto)
      (hg.1.continuousAt.tendsto.comp (hu y).continuousAt.tendsto) ?_
    apply (mem_closure_iff_frequently.mp (hA y)).mono
    intro z hz
    obtain ⟨hz',hinj⟩ := ha z hz
    have hl := (D.entire i).timePeriods_eq_of_lift D.e f.holomorphic
      (fun x hx ↦ (mem_regularValueOpen D.e _ _ _).mp hx.2 x rfl)
      (fun x hx ↦ verticalField_ne_zero_of_regular f.holomorphic f.surjective D.R D.U
        D.correction D.e hx.1 ((mem_regularValueOpen D.e _ _ _).mp hx.2))
      (fun c _ ↦ (f.connected c).isPreconnected) (verticalFlowDomain _ _ _ _).isOpen
      (fun x hx ↦ holomorphic_verticalField f.holomorphic f.surjective D.R D.U D.correction D.e hx.1)
      (fun x hx ↦ modelDifferential_verticalField f.holomorphic f.surjective D.R D.U
        D.correction D.e hx.1) hu hG hd hn hc hq hr hz' hinj
    exact (D.coeff_discriminant hz').trans (by rw [hl]; rfl)
  exact ((D.R.power (-12)).coeff_eq_zero_iff D.discriminant.val (i := i) (hi y)).not.mp
    (fun h ↦ hg.2 (he.symm.trans h))

end ComplexGeometry.IsEllipticFibration.PeriodData
