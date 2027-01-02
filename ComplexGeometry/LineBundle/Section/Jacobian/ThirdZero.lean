module

import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.LineBundle.Section.Jacobian.ZeroLocus
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
import ComplexGeometry.Algebra.AlternatingForm.PlaneWedgeRank

/-!
# Nonvanishing where the ratio restricts to a local parameter
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] {s t : H.sections}

theorem weightedJacobian_ne_of_parameters (k : Basis (Fin 2) ℂ E)
    {v : (H.power n).sections} (hz : v.val x = 0) (hs : s.val x ≠ 0)
    {F : E →ₗ[ℂ] ℂ} {c : ℂ} (hc : c ≠ 0) (hd : sectionDifferential v x = c • F)
    (hi : Injective ((modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x).prod F)) :
    (weightedJacobian k s t v).val x ≠ 0 := by
  rw [weightedJacobian_of_third_zero k s t hz,sectionBracket_eq_smul_ratio s t hs,hd]
  apply (planeWedge_ne_zero_iff k).mpr
  intro a b he
  apply hi
  have h₁ : s.val x ^ 2 * modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x a = s.val x ^ 2 * modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x b :=
    congrArg Prod.fst he
  have h₂ : c * F a = c * F b := congrArg Prod.snd he
  exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 hs) h₁) (mul_left_cancel₀ hc h₂)

end ComplexGeometry.LineCocycle
