module

import ComplexGeometry.Surface.Fibration.VerticalField.LocalCoefficient
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector
import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceChartVector
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Glue the vertical vectors using a continuous section of the base line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [FiniteDimensional ℂ E] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (s : B → ℂ) {x : X} {i : κ}

/-- A section of the base line, written in the preferred frames, cancels
the change of frame of the vertical vectors. -/
def weightedVerticalField (x : X) : E :=
  s (p x) • verticalVector hp R U e (R.indexAt (p x)) x

theorem weightedVerticalField_in_frame (hi : p x ∈ R.domain i) :
    weightedVerticalField hp R U e s x =
      R.coeff s i (p x) • verticalVector hp R U e i x := by
  rw [verticalVector_change hp R U e (R.mem_domain (p x)) hi,smul_smul,LineCocycle.coeff,
    mul_right_comm,mul_inv_cancel₀ (R.factor_ne_zero (R.mem_domain _) hi),one_mul]
  rfl

theorem modelDifferential_weightedVerticalField (x : X) :
    modelDifferential E ℂ p x (weightedVerticalField hp R U e s x) = 0 := by
  rw [weightedVerticalField,map_smul,modelDifferential_verticalVector,smul_zero]

theorem weightedVerticalField_eq_zero_iff (hU : U.val x ≠ 0) :
    weightedVerticalField hp R U e s x = 0 ↔ s (p x) = 0 ∨ modelDifferential E ℂ p x = 0 := by
  rw [weightedVerticalField,smul_eq_zero]
  apply or_congr_right
  constructor
  · intro h
    by_contra hn
    exact verticalVector_ne_zero hp R U e (R.mem_domain _) hU
      (LinearMap.surjective_iff_ne_zero.mpr hn) h
  · intro h
    rw [verticalVector,h,map_zero,smul_zero]

theorem continuousAt_chartVelocity_weightedVerticalField
    (hs : ∀ i, ContinuousOn (R.coeff s i) (R.domain i)) (hU : U.val x ≠ 0) :
    ContinuousAt (chartVelocity (weightedVerticalField hp R U e s) x) x := by
  let i := R.indexAt (p x)
  have hi : p x ∈ R.domain i := R.mem_domain _
  have hx := (R.domain i).isOpen.mem_nhds hi
  have hh := ((hs i).continuousAt hx).comp (hp x).continuousAt
  obtain ⟨c,hc,_,he⟩ := exists_verticalVector_unit hp R U e hi hU (mem_chart_source ℂ (p x))
  have hf := (contMDiffAt_curveParameter (p x)).comp x (hp x)
  apply (hh.smul (hc.smul (contMDiffAt_chartVector e hf).continuousAt)).congr_of_eventuallyEq
  filter_upwards [he,(hp x).continuousAt.eventually hx,
    (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hy' hys
  change preferredToChart hys (weightedVerticalField hp R U e s y) = _
  rw [weightedVerticalField_in_frame hp R U e s (show p y ∈ R.domain i from hy'),
    map_smul,hy hys]
  rfl

end ComplexGeometry
