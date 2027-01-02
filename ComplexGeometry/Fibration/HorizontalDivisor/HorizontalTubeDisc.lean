module

import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalSlice
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDiscFiber
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBoundary
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc
import ComplexGeometry.Manifold.Embedding.SliceCoordinates
import ComplexGeometry.Manifold.Open.OpenRestriction

/-!
# A closed smooth horizontal curve on an open tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

namespace HorizontalBox

variable (H : HorizontalBox E p b x)
  {w : ℂ} (hp : Continuous p) (U : Opens B)

/-- Only the part of the closed transverse disc lying over the base open. -/
def discOn (w : ℂ) : Set (fiberTube hp U) :=
  Subtype.val ⁻¹' H.disc w

theorem disjoint_discOn {v : ℂ} (hw : w ∈ H.parameters) (hv : v ∈ H.parameters)
    (hne : w ≠ v) : Disjoint (H.discOn hp U w) (H.discOn hp U v) :=
  (H.disjoint_disc hw hv hne).preimage _

theorem smooth_discOn [T2Space X] [T2Space B] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ X] (hw : w ∈ H.parameters) (hU : U ≤ H.baseOpen hp)
    (e : E ≃ₗ[ℂ] ℂ × ℂ) : IsSmoothHypersurface ℂ E (H.discOn hp U w) :=
  ⟨(H.compact_disc hw).isClosed.preimage continuous_subtypeVal,fun y hy ↦
    (H.slice_disc hp hw (y := y.val) hy (hU y.property) e).comap
      (isLocalDiffeomorph_subtypeVal _ y) (Eventually.of_forall fun _ ↦ Iff.rfl)⟩

theorem finite_inter_discOn [IsManifold 𝓘(ℂ) ∞ B] (hp' : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hw : w ∈ H.parameters) (y : U) :
    (H.discOn hp U w ∩ tubeProjection hp U ⁻¹' {y}).Finite := by
  apply ((H.finite_inter_fiber_disc hp' hw y.val).preimage
    (show Injective (Subtype.val : fiberTube hp U → X) from Subtype.val_injective).injOn).subset
  exact fun z hz ↦ ⟨hz.1,congrArg Subtype.val (show tubeProjection hp U z = y from hz.2)⟩

end HorizontalBox

end ComplexGeometry
