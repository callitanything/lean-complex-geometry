module

public import ComplexGeometry.Surface.Exceptional.ExceptionalKernel
public import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.Surface.Contraction.Exceptional
public import ComplexGeometry.Surface.Exceptional.RationalIntersection
public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Degree on the exceptional curve and the exceptional summand
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

open CategoryTheory Limits AlgebraicTopology

universe u v w

namespace Contraction

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ} (D : Contraction e i)

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [ParacompactSpace X]

/-- Evaluation of the line of the exceptional divisor, with no
compactness assumption on the ambient surface. -/
def exceptionalDegree : IntegralHomology X 2 →ₗ[ℤ] ℤ :=
  ((D.curve.isSmoothHypersurface (finrank_eq_two e)).line).chernPeriods

@[simp] theorem exceptionalDegree_class : D.exceptionalDegree D.exceptionalClass = -1 := by
  let H := D.curve.isSmoothHypersurface (finrank_eq_two e)
  unfold exceptionalDegree exceptionalClass
  rw [LineCocycle.chernPeriods_curveClass]
  change H.selfIntersection D.curve.holomorphic = -1
  rw [H.selfIntersection_eq_degree_normal _ D.curve.immersion,
    ← D.curve.selfIntersection_eq_degree_normal (finrank_eq_two e)]
  exact (D.curve.exceptional_iff (finrank_eq_two e)).mp D.exceptional

theorem zsmul_exceptionalClass_eq_zero_iff (k : ℤ) :
    k • D.exceptionalClass = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h,zero_smul]⟩
  have hh := congrArg D.exceptionalDegree h
  rw [map_zsmul,D.exceptionalDegree_class,map_zero] at hh
  simpa using hh

theorem canonical_chernPeriods_class :
    (canonicalLine E X).chernPeriods D.exceptionalClass = -1 := by
  unfold exceptionalClass
  rw [LineCocycle.chernPeriods_curveClass]
  have h := D.curve.adjunction_degree (finrank_eq_two e)
  rw [(D.curve.exceptional_iff (finrank_eq_two e)).mp D.exceptional] at h
  omega

end Contraction

end ComplexGeometry
