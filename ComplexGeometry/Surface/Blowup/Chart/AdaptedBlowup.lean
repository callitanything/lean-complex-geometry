module

public import ComplexGeometry.Surface.Resolution.Equation.PlaneBlowupChange
public import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates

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
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

omit [T2Space X] in
def centredCoordinates :
    PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) X (ℂ × ℂ) ∞ where
  toPartialEquiv := (centredChart e a).toPartialEquiv
  open_source := (centredChart e a).open_source
  open_target := (centredChart e a).open_target
  contMDiffOn_toFun := fun _ hx ↦ (contMDiffAt_centredChart e a hx).contMDiffWithinAt
  contMDiffOn_invFun := fun _ hz ↦ (contMDiffAt_centredChart_symm e a hz).contMDiffWithinAt

omit [T2Space X] in
theorem isLocalDiffeomorphAt_centredChart_symm :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ (centredChart e a).symm 0 :=
  (centredCoordinates e a).symm.isLocalDiffeomorphAt _ _ _ (zero_mem_centredChart_target e a)

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem centredChart_symm_zero : (centredChart e a).symm 0 = a :=
  (centredChart_symm_eq e a (zero_mem_centredChart_target e a)).mpr rfl

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem exists_exceptional_chart {p : PointBlowup e a} (hp : blowdown e a p = a) :
    ∃ (c : Bool) (z : ℂ), (0,z) ∈ (coord e a c).target ∧ (coord e a c).symm (0,z) = p := by
  let c := index p.direction
  have hc : p ∈ (coord e a c).source := by
    refine ⟨?_,mem_angle _⟩
    change blowdown e a p ∈ (centredChart e a).source
    rw [hp]
    exact mem_centredChart_source e a
  have h := (coord e a c).map_source hc
  have h₀ := coord_symm_eq_centre e a c h
  rw [(coord e a c).left_inv hc] at h₀
  have he : (0,(coord e a c p).2) = coord e a c p := Prod.ext (h₀.mp hp).symm rfl
  exact ⟨c,_,he.symm ▸ h,by rw [he,(coord e a c).left_inv hc]⟩

variable {φ : ℂ × ℂ → X}

/-- A local parametrization at the centre determines affine coordinates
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
  let f := h.localInverse ∘ (centredChart e a).symm
  have hf : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f 0 := by
    apply (isLocalDiffeomorphAt_centredChart_symm e a).comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ)
    rw [centredChart_symm_zero,← h0]
    exact h.localInverse_isLocalDiffeomorphAt
  have hf0 : f 0 = 0 := by
    rw [show f 0 = h.localInverse ((centredChart e a).symm 0) from rfl,
      centredChart_symm_zero]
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
    have hs := (contMDiffAt_centredChart_symm e a (zero_mem_centredChart_target e a)).continuousAt.tendsto
    rw [centredChart_symm_zero] at hs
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
