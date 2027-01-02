module

import ComplexGeometry.LineBundle.Section.Jacobian.Ratio
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
import ComplexGeometry.LineBundle.Section.Differential.BracketRatio

/-!
# The bracket detects critical points in either affine chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable (s t : H.sections)

theorem sectionBracket_swap (x : M) : sectionBracket t s x = -sectionBracket s t x := by
  rw [sectionBracket,sectionBracket,neg_sub]

theorem sectionBracket_eq_smul_ratio (hs : s.val x ≠ 0) :
    sectionBracket s t x = s.val x ^ 2 • modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x :=
  LinearMap.ext fun v ↦ sectionBracket_ratio s t hs v

theorem sectionBracket_zero_iff (hs : s.val x ≠ 0) :
    sectionBracket s t x = 0 ↔ modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x = 0 := by
  rw [sectionBracket_eq_smul_ratio s t hs,smul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hs)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (k : Basis (Fin 2) ℂ E) (u : (H.power n).sections)

theorem weightedJacobian_zero_of_bracket
    (hx : s.val x ≠ 0 ∨ t.val x ≠ 0) (hz : sectionBracket s t x = 0) :
    (weightedJacobian k s t u).val x = 0 := by
  rcases hx with hs | ht
  · rw [weightedJacobian_ratio k s t u hs,(sectionBracket_zero_iff s t hs).mp hz]
    simp [planeWedge]
  have ht' : sectionBracket t s x = 0 := by rw [sectionBracket_swap,hz,neg_zero]
  have he : (weightedJacobian k t s u).val x = 0 := by
    rw [weightedJacobian_ratio k t s u ht,(sectionBracket_zero_iff t s ht).mp ht']
    simp [planeWedge]
  rw [weightedJacobian_swap] at he
  exact neg_eq_zero.mp he

end ComplexGeometry.LineCocycle
