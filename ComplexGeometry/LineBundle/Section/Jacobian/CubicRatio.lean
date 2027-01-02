module

import ComplexGeometry.LineBundle.Section.Jacobian.RatioChart
public import ComplexGeometry.LineBundle.Morphism.Iso
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
import ComplexGeometry.LineBundle.Section.Identity

/-!
# The cubic ratio differs from the coordinate Jacobian by a unit
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {H : LineCocycle E M ι} (k : Basis (Fin 2) ℂ E)
  (s t : H.sections) {x : M}
  {u : (H.power 2).sections} {v : (H.power 3).sections}
  (i : (H.weightedJacobianLine 2).Iso (H.power 3))
  (he : v = i.sectionsEquiv (weightedJacobian k s t u)) (hx : s.val x ≠ 0)

include he hx in
theorem exists_cubic_ratio_unit :
    ∃ a : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x ∧ a x ≠ 0 ∧
      (fun y ↦ v.val y / s.val y ^ 3) =ᶠ[𝓝 x]
        fun y ↦ a y * chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x y := by
  let J := H.weightedJacobianLine 2
  let A := J.homLine (H.power 3)
  let h := A.coeff i.hom.val (A.indexAt x)
  let S := H.coeff s.val (H.indexAt x)
  have hn : h x ≠ 0 := by rw [show h x = i.hom.val x from A.coeff_indexAt _ _]; exact i.ne_zero x
  have hs : S x ≠ 0 := by rw [show S x = s.val x from H.coeff_indexAt _ _]; exact hx
  refine ⟨fun y ↦ h y * S y,(A.mem_sections_iff_at_index.mp i.hom.property x).mul
    (H.mem_sections_iff_at_index.mp s.property x),mul_ne_zero hn hs,?_⟩
  filter_upwards [weightedJacobian_coeff_ratio k s t u hx,
    (J.domain _).isOpen.mem_nhds (J.mem_domain x),(H.domain _).isOpen.mem_nhds (H.mem_domain x),
    (isOpen_nonzero s).mem_nhds hx] with y hy hy' hy'' hys
  let W := chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x
  change J.factor (J.indexAt y) (J.indexAt x) y * (weightedJacobian k s t u).val y =
    S y ^ 4 * W y at hy
  have hd : h y = (H.factor (H.indexAt y) (H.indexAt x) y ^ 3 * i.hom.val y) /
      J.factor (J.indexAt y) (J.indexAt x) y := by
    rw [show h y = A.coeff i.hom.val (J.indexAt x,(H.power 3).indexAt x) y from rfl,
      homLine_coeff,coeff]
    change H.factor _ _ _ ^ (3 : ℤ) * _ / _ = _
    rw [zpow_ofNat]
    rfl
  change v.val y / s.val y ^ 3 = h y * S y * W y
  have hj := J.factor_ne_zero (J.mem_domain y) hy'
  have hf := H.factor_ne_zero (H.mem_domain y) hy''
  rw [he,i.sectionsEquiv_apply,hd]
  unfold S at *
  simp only [coeff] at hy ⊢
  field_simp
  linear_combination i.hom.val y * hy

end ComplexGeometry.LineCocycle
