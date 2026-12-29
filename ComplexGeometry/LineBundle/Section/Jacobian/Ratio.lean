module

public import ComplexGeometry.LineBundle.Section.Jacobian.RatioDifferential
public import ComplexGeometry.LineBundle.Section.Jacobian.Section

/-!
# The Jacobian on the open set of the first section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (k : Basis (Fin 2) ℂ E) (s t : H.sections) (u : (H.power n).sections)

theorem weightedJacobian_ratio (hs : s.val x ≠ 0) :
    (weightedJacobian k s t u).val x =
      s.val x ^ (n + 2) *
      planeWedge k (modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x)
        (modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ n) x) := by
  let a := -(s.val x)⁻¹ • sectionDifferential s x
  have h₀ : sectionDifferential s x + s.val x • a = 0 := by
    simp [a,smul_smul,hs]
  have he := weightedWedge_change k n (s.val x) (t.val x) (u.val x)
    (sectionDifferential s x) (sectionDifferential t x) (sectionDifferential u x) 1 1 a
  simp only [one_mul,one_pow,one_smul,h₀] at he
  unfold a at he
  rw [weightedJacobian_apply,← he,sectionDifferential_ratio_frame s t hs,
    sectionDifferential_power_ratio_frame s u hs]
  simp only [weightedWedge,planeWedge,LinearMap.zero_apply,LinearMap.smul_apply,smul_eq_mul,pow_add]
  ring

theorem weightedJacobian_basePoint (hs : s.val x = 0) (ht : t.val x = 0) :
    (weightedJacobian k s t u).val x =
      n * u.val x * planeWedge k (sectionDifferential s x) (sectionDifferential t x) := by
  rw [weightedJacobian_apply,weightedWedge,hs,ht,zero_mul,zero_mul,sub_zero,zero_add]

end ComplexGeometry.LineCocycle
