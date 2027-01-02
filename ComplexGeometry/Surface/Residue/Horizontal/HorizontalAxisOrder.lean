module

import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalAxisLift
import ComplexGeometry.Divisor.Arc.OrderFromLift
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalCurve
public import ComplexGeometry.Manifold.Embedding.SliceAtlas
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTubeDisc
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Divisor.Multiplicity.MultiplicityPullback
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc

/-!
# Testing a section on a horizontal curve containing the central disc
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle TauCeti.RiemannSurface

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T1Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (U : Opens B)
  [T1Space X] (hb : b ∈ U) {D : Set (fiberTube hp.continuous U)}
  (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D)
  (H : HorizontalBox E p b x)

variable {κ ν : Type*} {K : LineCocycle E X κ} {t : K.sections}
  {N : LineCocycle E (fiberTube hp.continuous U) ν}
  (φ : (K.pullback (contMDiff_subtypeVal (U := fiberTube hp.continuous U))).Iso N)

include hb in
omit [T1Space B] in
theorem HorizontalBox.exists_order_lt_of_axis
    (hs : H.discOn hp.continuous U (H.chart x).1 ⊆ D)
    (ht : ∀ c : ℂ → X, c 0 = x → IsTransverseArc E (p ⁻¹' {b}) c →
        K.orderAlong t c < ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).orderAlong
          (fiberDivisorSection hp b) c) :
    letI := hD.smooth.embeddedAtlas.chartedSpace
    let j := hD.smooth.embeddedAtlas.contMDiff_val
    ∃ y : D, y.val.val = x ∧
      (N.pullback j).vanishingOrder (N.pullbackSections j
        (φ.sectionsEquiv (K.pullbackSections contMDiff_subtypeVal t))) y <
        localMultiplicity (tubeProjection hp.continuous U ∘ (Subtype.val : D → _)) y := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  obtain ⟨c,hc,he⟩ := H.exists_axis_lift hp.continuous hb hD.smooth.embeddedAtlas hs
  have he₀ : (c 0).val.val = x := he.eq_of_nhds.trans H.axis_zero
  have hf : p (c 0).val.val = b := by
    rw [he₀,← H.point_center]
    exact H.point_fiber H.center_mem
  refine ⟨c 0,he₀,vanishingOrder_lt_of_lift hp U hD.smooth.embeddedAtlas.contMDiff_val hb
    (hD.finite_preimage _) φ hc hf ?_⟩
  rw [orderAlong_congr t he,orderAlong_congr (fiberDivisorSection hp b) he]
  exact ht H.axis H.axis_zero H.axis_transverse

end ComplexGeometry
