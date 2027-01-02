module

import ComplexGeometry.Surface.Resolution.Equation.PlaneBlowupChange
import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Surface.Resolution.Equation.PlaneInverse

/-!
# Point blow-up charts adapted to arbitrary local coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

omit [T1Space X] in
def centeredCoordinates :
    PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) X (ℂ × ℂ) ∞ where
  toPartialEquiv := (centeredChart e a).toPartialEquiv
  open_source := (centeredChart e a).open_source
  open_target := (centeredChart e a).open_target
  contMDiffOn_toFun := fun _ hx ↦ (contMDiffAt_centeredChart e a hx).contMDiffWithinAt
  contMDiffOn_invFun := fun _ hz ↦ (contMDiffAt_centeredChart_symm e a hz).contMDiffWithinAt

omit [T1Space X] in
theorem isLocalDiffeomorphAt_centeredChart_symm :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ (centeredChart e a).symm 0 :=
  (centeredCoordinates e a).symm.isLocalDiffeomorphAt _ _ _ (zero_mem_centeredChart_target e a)

omit [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem centeredChart_symm_zero : (centeredChart e a).symm 0 = a :=
  (centeredChart_symm_eq e a (zero_mem_centeredChart_target e a)).mpr rfl

omit [T1Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem exists_exceptional_chart {p : PointBlowup e a} (hp : blowdown e a p = a) :
    ∃ (c : Bool) (z : ℂ), (0,z) ∈ (coord e a c).target ∧ (coord e a c).symm (0,z) = p := by
  let c := index p.direction
  have hc : p ∈ (coord e a c).source := by
    refine ⟨?_,mem_angle _⟩
    change blowdown e a p ∈ (centeredChart e a).source
    rw [hp]
    exact mem_centeredChart_source e a
  have h := (coord e a c).map_source hc
  have h₀ := coord_symm_eq_center e a c h
  rw [(coord e a c).left_inv hc] at h₀
  have he : (0,(coord e a c p).2) = coord e a c p := Prod.ext (h₀.mp hp).symm rfl
  exact ⟨c,_,he.symm ▸ h,by rw [he,(coord e a c).left_inv hc]⟩

variable {φ : ℂ × ℂ → X}

/-- A local parametrization at the center determines affine coordinates
near every point of the exceptional divisor. The second chart is used
only for the vertical direction, at slope zero in that chart. -/
theorem exists_adapted_chart
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ 0) (h0 : φ 0 = a)
    {p : PointBlowup e a} (hp : blowdown e a p = a) :
    ∃ (d : Bool) (b : ℂ) (ψ : ℂ × ℂ → PointBlowup e a),
      (d = true → b = 0) ∧ ψ (0,b) = p ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ ψ (0,b) ∧
      blowdown e a ∘ ψ =ᶠ[𝓝 (0,b)] φ ∘ model d := by
  obtain ⟨c,z,hz,hp'⟩ := exists_exceptional_chart e a hp
  let f := h.localInverse ∘ (centeredChart e a).symm
  have hf : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f 0 := by
    apply (isLocalDiffeomorphAt_centeredChart_symm e a).comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ)
    rw [centeredChart_symm_zero,← h0]
    exact h.localInverse_isLocalDiffeomorphAt
  have hf0 : f 0 = 0 := by
    rw [show f 0 = h.localInverse ((centeredChart e a).symm 0) from rfl,
      centeredChart_symm_zero]
    exact (congrArg h.localInverse h0.symm).trans (h.localInverse_left_inv h.localInverse_mem_target)
  obtain ⟨d,b,H,hb,hH,hD,he⟩ := exists_liftedCoordinate hf hf0 c z
  let ψ : ℂ × ℂ → PointBlowup e a := (coord e a c).symm ∘ hD.localInverse
  have hi : hD.localInverse (0,b) = (0,z) :=
    hH ▸ hD.localInverse_left_inv hD.localInverse_mem_target
  have hI := hD.localInverse_isLocalDiffeomorphAt
  rw [hH] at hI
  refine ⟨d,b,ψ,hb,(congrArg (coord e a c).symm hi).trans hp',?_,?_⟩
  · apply hI.comp 𝓘(ℂ,E) (PointBlowup e a)
    rw [hi]
    exact (localCoordinates e a c).symm.isLocalDiffeomorphAt _ _ _ hz
  · have ht := hI.contMDiffAt.continuousAt.tendsto
    rw [hi] at ht
    have hs := (contMDiffAt_centeredChart_symm e a (zero_mem_centeredChart_target e a)).continuousAt.tendsto
    rw [centeredChart_symm_zero] at hs
    have hl := h.localInverse_eventuallyEq_right
    rw [h0] at hl
    have hm := (analyticAt_model c (0,z)).continuousAt.tendsto
    rw [(model_eq_zero _ _).mpr rfl] at hm
    have hr := hD.localInverse_eventuallyEq_right
    rw [hH] at hr
    filter_upwards [ht.eventually he,hr,
      ht.eventually (hm.eventually (hs.eventually hl))]
      with q hq hv hu
    change ((coord e a c).symm (hD.localInverse q)).base = φ (model d q)
    rw [show H (hD.localInverse q) = q from hv] at hq
    rw [base_coord_symm, hq]
    exact hu.symm

end PointBlowup

end ComplexGeometry
