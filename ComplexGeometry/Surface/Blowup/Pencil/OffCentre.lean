module

public import ComplexGeometry.Surface.Blowup.Pencil.Resolution

/-!
# Values of the resolved pencil away from its centre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X]
  {ι : Type*} {H : LineCocycle E X ι} {s t : H.sections}
  {u : E ≃L[ℂ] ℂ × ℂ} {a : X} (D : PencilResolution u a s t)

open RiemannSphere

variable {y : PointBlowup u a}

theorem projection_infinity_iff (hy : blowdown u a y ≠ a) :
    D.projection y = infinity ↔ t.val (blowdown u a y) = 0 := by
  have hn := mt (exceptionalSection_zero_iff u a y).mp hy
  rw [projection,pencilMap_eq_infinity_iff,← D.denominator_mul,mul_eq_zero,or_iff_left hn]

theorem projection_coe_iff (c : ℂ) (hy : blowdown u a y ≠ a) :
    D.projection y = ↑c ↔
      t.val (blowdown u a y) ≠ 0 ∧
      s.val (blowdown u a y) / t.val (blowdown u a y) = c := by
  by_cases h : t.val (blowdown u a y) = 0
  · rw [(D.projection_infinity_iff hy).mpr h]
    exact iff_of_false (Ne.symm (OnePoint.coe_ne_infty c)) (fun hh ↦ hh.1 h)
  rw [← D.denominator_mul] at h
  obtain ⟨ht,hn⟩ := mul_ne_zero_iff.mp h
  rw [projection,pencilMap_finite _ _ _ ht,OnePoint.coe_injective.eq_iff,
    ← D.numerator_mul,← D.denominator_mul,and_iff_right h,mul_div_mul_right _ _ hn]

end ComplexGeometry.PointBlowup.PencilResolution
