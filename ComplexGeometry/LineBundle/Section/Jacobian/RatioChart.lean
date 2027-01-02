module

import ComplexGeometry.LineBundle.Section.Jacobian.Ratio
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# The local equation in a common trivialization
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

theorem weightedJacobian_coeff_ratio (hs : s.val x ≠ 0) :
    (H.weightedJacobianLine n).coeff (weightedJacobian k s t u).val
      ((H.weightedJacobianLine n).indexAt x) =ᶠ[𝓝 x]
      (H.coeff s.val (H.indexAt x)) ^ (n + 2) *
        chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ n) x := by
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    (isOpen_nonzero s).mem_nhds hs] with y hy hy'
  change (transition E y x y * H.factor (H.indexAt y) (H.indexAt x) y ^ ((n : ℤ) + 2)) *
    (weightedJacobian k s t u).val y = H.coeff s.val (H.indexAt x) y ^ (n+2) * _
  rw [weightedJacobian_ratio k s t u hy',chartWedge_eq _ _ _ hy,
    show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by simp,zpow_natCast,coeff,mul_pow]
  ring

theorem weightedJacobian_zero_iff (hs : s.val x ≠ 0) :
    (weightedJacobian k s t u).val x = 0 ↔
      chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ n) x x = 0 := by
  rw [weightedJacobian_ratio k s t u hs,chartWedge_self]
  exact mul_eq_zero_iff_left (pow_ne_zero _ hs)

theorem sectionDifferential_weightedJacobian (hs : s.val x ≠ 0)
    (hz : (weightedJacobian k s t u).val x = 0) :
    sectionDifferential (weightedJacobian k s t u) x =
      s.val x ^ (n + 2) • modelDifferential E ℂ
        (chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ n) x) x := by
  have hf := H.contMDiffAt_div t s hs
  have hg := (H.power n).contMDiffAt_div u (H.powSection s n) (x := x) (pow_ne_zero n hs)
  have hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (H.coeff s.val (H.indexAt x) ^ (n+2)) x :=
    (H.mem_sections_iff_at_index.mp s.property x).pow _
  have he := weightedJacobian_coeff_ratio k s t u hs
  have h₀ := (weightedJacobian_zero_iff k s t u hs).mp hz
  apply LinearMap.ext
  intro v
  refine (DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v).trans ?_
  have hj : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ n) x) x :=
    contMDiffAt_chartWedge k hf hg
  exact (modelDifferential_mul hp hj v).trans (by
    rw [h₀,zero_mul,add_zero,Pi.pow_apply,H.coeff_indexAt]; rfl)

end ComplexGeometry.LineCocycle
