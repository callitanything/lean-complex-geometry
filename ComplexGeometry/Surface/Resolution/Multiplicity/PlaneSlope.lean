module

public import ComplexGeometry.Surface.Resolution.Multiplicity.PlaneDirection
import ComplexGeometry.Surface.Resolution.Equation.PlaneInverse

/-!
# Coordinate changes between affine blow-up charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {f g : ℂ × ℂ → ℂ × ℂ} {c d : Bool} {z : ℂ}

def chartSlope (d : Bool) (v : ℂ × ℂ) : ℂ :=
  axis (!d) v / axis d v

theorem smul_model_chartSlope {v : ℂ × ℂ} (hv : axis d v ≠ 0) :
    axis d v • model d (1,chartSlope d v) = v := by
  cases d <;> simp [chartSlope,axis,model,Prod.smul_mk,smul_eq_mul,Prod.ext_iff] at hv ⊢ <;>
    exact mul_div_cancel₀ _ hv

theorem eq_of_model_eq {p q : ℂ × ℂ} (hp : p.1 ≠ 0)
    (he : model c q = model c p) : q = p := by
  have hf : q.1 = p.1 := by simpa only [axis_model] using congrArg (axis c) he
  refine Prod.ext hf (mul_left_cancel₀ hp ?_)
  cases c
  · simpa [model,hf] using congrArg Prod.snd he
  · simpa [model,hf] using congrArg Prod.fst he

/-- Change coordinates over the point using the chosen nonzero
component of the divided vector. -/
def liftedCoordinate (f : ℂ × ℂ → ℂ × ℂ) (c d : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 * axis d (liftedDirection f c p), chartSlope d (liftedDirection f c p))

@[simp] theorem liftedCoordinate_zero (f : ℂ × ℂ → ℂ × ℂ) (c d : Bool) (z : ℂ) :
    liftedCoordinate f c d (0,z) = (0,chartSlope d (liftedDirection f c (0,z))) := by
  simp [liftedCoordinate]

theorem analyticAt_liftedCoordinate (hf : AnalyticAt ℂ f 0)
    (hd : axis d (liftedDirection f c (0,z)) ≠ 0) :
    AnalyticAt ℂ (liftedCoordinate f c d) (0,z) := by
  have ha := analyticAt_liftedDirection hf c z
  have hu := (analyticAt_axis d _).comp ha
  exact (analyticAt_fst.mul hu).prod (((analyticAt_axis (!d) _).comp ha).div hu hd)

theorem model_liftedCoordinate (h0 : f 0 = 0) {p : ℂ × ℂ}
    (hd : axis d (liftedDirection f c p) ≠ 0) :
    model d (liftedCoordinate f c d p) = f (model c p) := by
  rw [liftedCoordinate,model_smul,mul_smul,smul_model_chartSlope hd,smul_liftedDirection h0]

theorem axis_liftedDirection_inverse (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h0 : f 0 = 0) (he : g ∘ f =ᶠ[𝓝 0] id)
    (hd : axis d (liftedDirection f c (0,z)) ≠ 0) :
    axis c (liftedDirection g d (0,chartSlope d (liftedDirection f c (0,z)))) ≠ 0 := by
  have hl : LeftInverse (fderiv ℂ g 0) (fderiv ℂ f 0) := by
    have h := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ (by rw [h0]; exact hg.differentiableAt) hf.differentiableAt,
      h0,fderiv_id] at h
    exact fun x ↦ DFunLike.congr_fun h x
  have hh := congrArg (fderiv ℂ g 0) (smul_model_chartSlope hd)
  rw [map_smul,← liftedDirection_zero hg] at hh
  have hv : fderiv ℂ g 0 (liftedDirection f c (0,z)) = model c (1,z) := by
    rw [liftedDirection_zero hf]
    exact hl _
  have ha := congrArg (axis c) (hh.trans hv)
  rw [axis_smul,axis_model] at ha
  intro hn
  simp [hn] at ha

end PointBlowup

end ComplexGeometry
