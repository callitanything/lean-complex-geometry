module

import ComplexGeometry.Fibration.Parameter.ParameterMultiplicity
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Divisor.Multiplicity.OrderPullback

/-!
# The full fiber order on a curve in an open tube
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
  {Y : Type} [TopologicalSpace Y] [T1Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  {i : Y → fiberTube hp.continuous U} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  {y : Y} (hb : b ∈ U) (hf : ((tubeProjection hp.continuous U ∘ i) ⁻¹' {⟨b,hb⟩}).Finite)
  (hy : p (i y).val = b)

include hf hy in
omit [T1Space B] in
theorem vanishingOrder_fiberDivisorSection_on_tube :
    let F := (CurveDivisor.line (CurveDivisor.point b)).pullback hp
    let j := (contMDiff_subtypeVal (U := fiberTube hp.continuous U)).comp hi
    (F.pullback j).vanishingOrder (F.pullbackSections j (fiberDivisorSection hp b)) y =
      localMultiplicity (tubeProjection hp.continuous U ∘ i) y := by
  let L := CurveDivisor.line (CurveDivisor.point b)
  let s := CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)
  let q := tubeProjection hp.continuous U ∘ i
  have hq := (contMDiff_tubeProjection hp U).comp hi
  have hqy : q y = ⟨b,hb⟩ := Subtype.ext hy
  change ((L.restrict U).pullback hq).vanishingOrder
    ((L.restrict U).pullbackSections hq (L.toOpen U s)) y = _
  rw [vanishingOrder_pullbackSections,vanishingOrder_toOpen]
  have h : L.vanishingOrder s (q y).val = 1 := by
    rw [hqy]
    exact (CurveDivisor.isPointSection b).simple
  rw [h,one_mul]
  have hf' : (q ⁻¹' {q y}).Finite := by rw [hqy]; exact hf
  exact curveOrderAt_parameter_comp hq.continuous.continuousAt hf' rfl

end ComplexGeometry
