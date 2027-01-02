module

import ComplexGeometry.Surface.Residue.Evaluation.TransverseNondivision
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Finding a transverse test for a whole fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {Z : Set X} (hf : (Z ∩ p ⁻¹' {b}).Finite)
  {κ : Type*} {K : LineCocycle E X κ} {t : K.sections}

include hc hpr e hf in
omit [T2Space B] in
theorem exists_transverse_order_lt_fiber
    (hn : ¬ DividesSection (fiberDivisorSection hp b) t) :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∀ c : ℂ → X, c 0 = x → IsTransverseArc E (p ⁻¹' {b}) c →
        K.orderAlong t c < ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).orderAlong
          (fiberDivisorSection hp b) c := by
  have d : Module.finrank ℂ E = 2 := by rw [e.finrank_eq,Module.finrank_prod]; simp
  have hD : IsCompactDivisor (fiberDivisorSection hp b) :=
    ⟨hc,by rw [fiberDivisor_support]; exact hpr.isCompact_preimage isCompact_singleton⟩
  rw [← fiberDivisor_support hp b] at hf ⊢
  exact hD.exists_transverse_order_lt d hf hn

end ComplexGeometry
