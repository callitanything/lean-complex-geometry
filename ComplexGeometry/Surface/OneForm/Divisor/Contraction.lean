module

public import ComplexGeometry.Surface.OneForm.Divisor.Divisibility
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Algebra.AlternatingForm.SurfaceVectorChange

/-!
# Contraction of a one-form after removing a divisor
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

omit [FiniteDimensional ℂ E] in
theorem contracted_chart {x y : X} (hy : y ∈ (chartAt E x).source)
    (α : holomorphicOneForms E X) :
    preferredToChart hy (surfaceVector e (α.val y).toLinearMap) =
      transition E x y y • surfaceVector e (chartCovector α.val x y).toLinearMap := by
  rw [surfaceVector_change, det_preferredToChart]
  rfl

theorem contracted_product {x y : X} (hy : y ∈ (chartAt E x).source)
    (hd : y ∈ D.domain (D.indexAt x)) {v : E}
    (he : s.val y • v = surfaceVector e (α.val y).toLinearMap) :
    let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
    D.coeff s.val (D.indexAt x) y •
      (L.factor (L.indexAt x) (L.indexAt y) y • preferredToChart hy v) =
      surfaceVector e (chartCovector α.val x y).toLinearMap := by
  have h := contracted_chart e hy α
  rw [← he,map_smul] at h
  have hc := transition_ne_zero hy (mem_chart_source E y)
  have ht := D.factor_ne_zero (D.mem_domain y) hd
  change (D.factor (D.indexAt y) (D.indexAt x) y * s.val y) •
    ((transition E x y y ^ (-1 : ℤ) * D.factor (D.indexAt x) (D.indexAt y) y) •
      preferredToChart hy v) = _
  rw [← inv_smul_smul₀ hc (surfaceVector e (chartCovector α.val x y).toLinearMap),← h,smul_smul,smul_smul,
    ← D.factor_inv (D.mem_domain y) hd,zpow_neg,zpow_one]
  congr 1
  field_simp

omit [FiniteDimensional ℂ E] in
/-- Local contraction uses the two coefficients in the order second,
negative first. Both quotients use the same preferred equation. -/
theorem DividesForm.exists_contracted (h : DividesForm s α) (x : X) :
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      ∀ᶠ y in 𝓝 x, D.coeff s.val (D.indexAt x) y • W y = surfaceVector e (chartCovector α.val x y).toLinearMap := by
  obtain ⟨g,hg,eg⟩ := h x (e.symm (0,1))
  obtain ⟨f,hf,ef⟩ := h x (e.symm (1,0))
  refine ⟨fun y ↦ e.symm (g y,-f y),
    e.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp x
      (hg.prodMk_space hf.neg),?_⟩
  filter_upwards [eg,ef] with y hy hz
  apply e.injective
  rw [map_smul,e.apply_symm_apply,surfaceVector_apply,e.apply_symm_apply]
  exact Prod.ext hy (by simpa [smul_neg,smul_eq_mul] using congrArg Neg.neg hz)

end ComplexGeometry.holomorphicOneForms
