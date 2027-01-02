module

import ComplexGeometry.Surface.OneForm.Divisor.Contraction
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Surface.OneForm.Divisor.Divisibility
import ComplexGeometry.LineBundle.Section.Tangent.Extension

/-!
# A tangent bundle map obtained by dividing a one-form
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type} {D : LineCocycle E X ι} {s : D.sections}
  {α β : holomorphicOneForms E X}
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- The product equation includes the points on the divisor.
No finiteness of the zero locus of the quotient is required. -/
theorem DividesForm.exists_tangent_map (h : DividesForm s α)
    (hd : Dense {x | s.val x ≠ 0}) :
    let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      ∀ x : X, s.val x • (V x : E) = surfaceVector e (α.val x).toLinearMap := by
  let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
  let Z := fun y ↦ (s.val y)⁻¹ • surfaceVector e (α.val y).toLinearMap
  let P (x : X) (v : E) := s.val x • v = surfaceVector e (α.val x).toLinearMap
  suffices hh : ∀ x : X, ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ P x (W x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ {z | s.val z ≠ 0} →
        W y = L.factor (L.indexAt x) (L.indexAt y) y • chartVelocity Z x y by
    obtain ⟨V,hV,hP,_⟩ := L.exists_tangent_map_of_chart_extensions hd Z P hh
    exact ⟨V,hV,hP⟩
  intro x
  obtain ⟨W,hW,hw⟩ := h.exists_contracted e x
  refine ⟨W,hW,?_,?_⟩
  · have he := hw.self_of_nhds
    rwa [coeff_indexAt,chartCovector_self] at he
  filter_upwards [hw,(D.domain _).isOpen.eventually_mem (D.mem_domain x),
    (chartAt E x).open_source.eventually_mem (mem_chart_source E x)] with y hy ha hb
  intro hn
  have hz : s.val y • Z y = surfaceVector e (α.val y).toLinearMap := smul_inv_smul₀ hn _
  exact (smul_right_injective E ((D.coeff_eq_zero_iff s.val ha).not.mpr hn))
    (hy.trans (contracted_product e hb ha hz).symm)

end ComplexGeometry.holomorphicOneForms
