module

public import ComplexGeometry.Analysis.PlaneCurve.VerticalCenter
public import ComplexGeometry.Surface.Blowup.PointIncidence
import ComplexGeometry.Analysis.PlaneCurve.VerticalContact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar

/-!
# A point of unchanged multiplicity has slope zero in a centered chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {G F : ℂ × ℂ → ℂ} {n m : ℕ}

/-- The omitted direction of a chart cannot meet the strict transform
when the vertical line attains the multiplicity. -/
theorem ne_zero_vertical_direction (hg : AnalyticAt ℂ G (0,0))
    (hf : verticalOrder F (0,0) = n)
    (he : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), F (model true p) = p.1^n * G p) :
    G (0,0) ≠ 0 := by
  have ht : Tendsto (fun z : ℂ ↦ (z,(0 : ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have hu : (fun z ↦ F (0,z)) =ᶠ[𝓝 (0 : ℂ)]
      (id ^ n : ℂ → ℂ) * (fun z ↦ G (z,0)) := by
    filter_upwards [ht.eventually he] with z hz
    simpa [model] using hz
  have ha : AnalyticAt ℂ (fun z ↦ G (z,0)) 0 :=
    hg.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  change analyticOrderAt (fun z ↦ F (0,z)) 0 = n at hf
  rw [analyticOrderAt_congr hu,analyticOrderAt_mul (analyticAt_id.pow _) ha,
    analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one] at hf
  exact ha.analyticOrderAt_eq_zero.mp
    (ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top n) (hf.trans (add_zero _).symm))

theorem persistent_slope {c : Bool} {b : ℂ}
    (hc : c = true → b = 0) (hf : IsVerticallyCentered F m)
    (hg : AnalyticAt ℂ G (0,b)) (h0 : G (0,b) = 0)
    (hm : ↑(m+1 : ℕ) ≤ verticalOrder G (0,b))
    (he : ∀ᶠ p in 𝓝 ((0,b) : ℂ × ℂ), F (model c p) = p.1^(m+1) * G p) :
    c = false ∧ b = 0 := by
  cases c
  · exact ⟨rfl,IsPlaneTransformAt.slope_eq_zero (F := F) (G := G) ⟨hg,he⟩ hf hm⟩
  · obtain rfl := hc rfl
    exact (ne_zero_vertical_direction hg hf.order he h0).elim

end PointBlowup

end ComplexGeometry
