module

public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection

/-!
# Density off a fiber on a restricted tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})

include hc in
omit [T2Space B] in
theorem dense_fiberDivisor_onTube {U : Opens B} (hb : b ∈ U) :
    Dense {y | (fiberDivisorSection (contMDiff_tubeProjection hp U) ⟨b,hb⟩).val y ≠ 0} := by
  apply (hc.preimage (fiberTube hp.continuous U).isOpen.isOpenMap_subtypeVal).mono
  intro y hy he
  have h : tubeProjection hp.continuous U y = ⟨b,hb⟩ :=
    (fiberDivisorSection_zero_iff (contMDiff_tubeProjection hp U) _ y).mp he
  exact hy ((fiberDivisorSection_zero_iff hp b y.val).mpr (congrArg Subtype.val h))

end ComplexGeometry
