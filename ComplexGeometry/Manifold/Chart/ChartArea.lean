module

public import ComplexGeometry.Algebra.AlternatingForm.PlaneArea
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# Area of the tangent and a fixed test vector in local coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}

theorem chartDifferential_at_center {F D Y Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup D] [NormedSpace ℂ D]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
    [TopologicalSpace Z] [ChartedSpace D Z] [IsManifold 𝓘(ℂ,D) ∞ Z]
    (f : Y → Z) (y : Y) : chartDifferential F D f y y = modelDifferential F D f y := by
  ext v
  simp only [chartDifferential, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [tangentCoordChange_self (by simp),tangentCoordChange_self (by simp)]

variable [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E)

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem contMDiffAt_planeArea {u : B → E} {b : B}
    (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ u b) (v : E) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y ↦ planeArea e (u y) v) b := by
  have h (j : Fin 2) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y ↦ e.coord j (u y)) b :=
    (e.coord j).toContinuousLinearMap.contMDiff.contMDiffAt.comp b hu
  exact ((h 0).mul contMDiffAt_const).sub (contMDiffAt_const.mul (h 1))

omit [FiniteDimensional ℂ E] in
theorem planeArea_chartDifferential {a x : B} (ha : x ∈ (chartAt ℂ a).source)
    (hm : i x ∈ (chartAt E (i a)).source) (v : E) :
    planeArea e (chartDifferential ℂ E i a x 1) v =
      transition E (i a) (i x) (i x) * (transition ℂ x a x *
        planeArea e (modelDifferential ℂ E i x 1) ((preferredToChart hm).symm v)) := by
  have hc : (preferredToChart ha).symm 1 = transition ℂ x a x := by
    rw [transition,LinearMap.det_ring]
    rfl
  have he : chartDifferential ℂ E i a x 1 =
      preferredToChart hm (transition ℂ x a x • modelDifferential ℂ E i x 1) := by
    rw [chartDifferential_eq ha hm]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hc]
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [he,← det_preferredToChart hm,← planeArea_smul,← planeArea_map]
  simp

end ComplexGeometry
