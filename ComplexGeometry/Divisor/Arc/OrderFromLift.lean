module

import ComplexGeometry.Fibration.Parameter.FiberHorizontalOrder
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Divisor.Multiplicity.CurveMultiplicity
import ComplexGeometry.Divisor.Multiplicity.MultiplicityPullback

/-!
# Strict comparison of orders after lifting a germ to the horizontal curve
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

variable {κ ν : Type*} {K : LineCocycle E X κ} {t : K.sections}
  {N : LineCocycle E (fiberTube hp.continuous U) ν}
  (φ : (K.pullback (contMDiff_subtypeVal (U := fiberTube hp.continuous U))).Iso N)

include hf in
omit [T1Space B] in
/-- No assumption on the derivative of the chosen parametrization is needed. -/
theorem vanishingOrder_lt_of_lift {c : ℂ → Y} (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ c 0)
    (hc0 : p (i (c 0)).val = b)
    (ht : K.orderAlong t (fun z ↦ (i (c z)).val) <
      ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).orderAlong
        (fiberDivisorSection hp b) (fun z ↦ (i (c z)).val)) :
    (N.pullback hi).vanishingOrder (N.pullbackSections hi
      (φ.sectionsEquiv (K.pullbackSections contMDiff_subtypeVal t))) (c 0) <
        localMultiplicity (tubeProjection hp.continuous U ∘ i) (c 0) := by
  let F := (CurveDivisor.line (CurveDivisor.point b)).pullback hp
  let j := (contMDiff_subtypeVal (U := fiberTube hp.continuous U)).comp hi
  let a := φ.sectionsEquiv (K.pullbackSections contMDiff_subtypeVal t)
  have hu : (N.pullback hi).orderAlong (N.pullbackSections hi a) c =
      K.orderAlong t (fun z ↦ (i (c z)).val) := by
    rw [orderAlong_pullback]
    exact φ.orderAlong_eq _ ((hi _).comp 0 hc)
  have hh : (N.pullback hi).orderAlong (N.pullbackSections hi a) c <
      (F.pullback j).orderAlong (F.pullbackSections j (fiberDivisorSection hp b)) c :=
    hu.trans_lt ht
  rw [orderAlong_curve _ hc, orderAlong_curve _ hc] at hh
  have he : (F.pullback j).vanishingOrder
      (F.pullbackSections j (fiberDivisorSection hp b)) (c 0) =
      localMultiplicity (tubeProjection hp.continuous U ∘ i) (c 0) :=
    vanishingOrder_fiberDivisorSection_on_tube hp U hi hb hf hc0
  rw [he] at hh
  exact lt_of_not_ge fun h ↦ hh.not_ge (mul_le_mul_left h _)

end ComplexGeometry
