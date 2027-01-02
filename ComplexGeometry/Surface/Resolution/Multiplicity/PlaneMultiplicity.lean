module

import ComplexGeometry.Divisor.DefiningSection.DefiningPlaneEquation
import ComplexGeometry.Surface.Blowup.Transform.TransformOrder
public import ComplexGeometry.Analysis.PlaneCurve.VerticalOrder
public import ComplexGeometry.Divisor.Equation.PlaneEquation
public import ComplexGeometry.Surface.Blowup.Transform.TotalTransform
import ComplexGeometry.Divisor.Arc.PlaneArcOrder
import ComplexGeometry.Surface.Blowup.Chart.DirectionChart
import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar

/-!
# Testing multiplicity in a vertical direction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {s : L.sections}
  {x : X} {φ : ℂ × ℂ → X} {p : ℂ × ℂ} {F : ℂ × ℂ → ℂ}

theorem IsPlaneEquation.multiplicityAt_le (h : IsPlaneEquation s φ F p) :
    L.multiplicityAt s (φ p) ≤ verticalOrder F p := by
  let v := fun z : ℂ ↦ (p.1,p.2+z)
  have hv : v 0 = p := by simp [v]
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ v 0 :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id))
  have hh := multiplicityAt_le_orderAlong s
    ((show ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ (v 0) by rw [hv]; exact h.chart.contMDiffAt).comp 0 ha)
  rw [← h.orderAlong_vertical]
  simpa only [comp_apply,hv] using! hh

end LineCocycle

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem orderAlong_exceptional_coord {c : Bool} {b : ℂ}
    (hb : (0,b) ∈ (coord e a c).target) :
    (exceptionalLine e a).orderAlong (exceptionalSection e a)
      (fun z ↦ (coord e a c).symm (z,b)) = 1 := by
  have h := (localCoordinates e a c).symm.isLocalDiffeomorphAt _ _ _ hb
  have he : IsPlaneEquation (exceptionalSection e a) (coord e a c).symm Prod.fst (0,b) := by
    apply (isDefiningSection_exceptional e a).isPlaneEquation_fst h
    filter_upwards [(coord e a c).open_target.mem_nhds hb] with q hq
    rw [range_exceptional]
    exact coord_symm_eq_center e a c hq
  exact (he.orderAlong_eq (analyticAt_id.prod analyticAt_const) rfl).trans analyticOrderAt_id

include e hs in
theorem exists_vertical_order_eq_multiplicity :
    ∃ (φ : ℂ × ℂ → X) (F : ℂ × ℂ → ℂ), φ 0 = a ∧
      IsPlaneEquation s φ F 0 ∧ verticalOrder F (0,0) = L.multiplicityAt s a := by
  obtain ⟨b,hb⟩ := exists_ne_zero_exceptional e a s hs
  obtain ⟨φ,c,z,hφ,h0,hz,hp,he⟩ := exists_direction_chart e a
    (p := exceptional e a b) rfl
  have hF := IsPlaneEquation.of_coeff s hφ
  refine ⟨φ,_,h0,hF,?_⟩
  let d : ℂ → PointBlowup e a := fun w ↦ (coord e a c).symm (w,z)
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ d 0 :=
    (contMDiffAt_coord_symm e a c hz).comp 0
      (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const))
  have hn : (strictTransformLine e a s).orderAlong (strictTransform e a s hs) d = 0 :=
    (orderAlong_eq_zero hd).mpr (by simpa only [d,hp] using hb)
  rw [← hF.orderAlong_axis,funext he]
  have ho := orderAlong_strictTransform e a s hs hd
  have hx : (exceptionalLine e a).orderAlong (exceptionalSection e a) d = 1 :=
    orderAlong_exceptional_coord e a hz
  rw [hn,hx,mul_one,zero_add] at ho
  exact ho

end PointBlowup

end ComplexGeometry
