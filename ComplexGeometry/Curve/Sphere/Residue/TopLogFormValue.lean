module
public import ComplexGeometry.Curve.Residue.Trace.Value
public import ComplexGeometry.Curve.Sphere.Residue.LogClass
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Global
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Curve.Residue.PlaneIntegral

/-!
# Point values of the logarithmic density in coordinates

This internal comparison transfers the coordinate display of a logarithmic density
to values of its typed smooth form. It allows any linear coordinate on the model.
-/

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ComplexGeometry.LineCocycle ComplexGeometry.SerreDuality ComplexGeometry.ResidueTrace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open Function Filter Set TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Topology Real ComplexConjugate
public noncomputable section
namespace ComplexGeometry.RiemannSphere
attribute [-instance] CommCStarAlgebra.toNormedCommRing
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (sc : ℂ ≃L[ℂ] (Fin 1 → ℂ))

private theorem point_value (τ : closedDolbeaultForms (trivialData ℂ RiemannSphere sc) 1 1)
    (χ : ℝ → ℝ)
    (ha : ∀ (z : ℂ) (i : Fin 1), Form.point τ.val
        (ScalarForm.display (chartDisplay RiemannSphere sc origin ⊤)) (↑z : RiemannSphere) i =
          (-((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) / (Complex.normSq (sc 1 0) : ℂ)) •
            (Bidegree.basisGen .anti (0 : Fin 1) * OneVariable.dw))
    (z : ℂ) :
    Form.point τ.val (pointDisplay sc origin) (↑z : RiemannSphere) 0 =
      (-((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) / (Complex.normSq (sc 1 0) : ℂ)) •
        (Bidegree.basisGen .anti (0 : Fin 1) * OneVariable.dw) := by
  have h := ha z 0
  have hx : (↑z : RiemannSphere) ∈ (chartAt ℂ origin).source := by
    rw [show origin = (↑(0 : ℂ) : RiemannSphere) from rfl, chartAt_coe]
    simpa only [chartAt_coe] using (mem_chart_source ℂ (↑z : RiemannSphere))
  have hh := Form.point_cut τ.val (pointDisplay sc origin) ⊤
    (mem_pointDisplay sc hx) trivial trivial 0
  change Form.point τ.val (ScalarForm.display (chartDisplay RiemannSphere sc origin ⊤))
      (↑z : RiemannSphere) 0 = _ at hh
  rw [← hh]

  exact h

private theorem coordinate_scale (u : ℂ) : sc u 0 = u * sc 1 0 := by
  have h := congrFun (sc.map_smul u (1 : ℂ)) 0
  simpa only [smul_eq_mul, mul_one, Pi.smul_apply] using h

private theorem realize_density_general (u v : ℂ) :
    realize 2 (basisGen .anti (0 : Fin 1) * OneVariable.dw)
      ![sc u, sc v] = conj (sc u 0) * sc v 0 - conj (sc v 0) * sc u 0 := by
  have hswap : basisGen .anti (0 : Fin 1) * OneVariable.dw =
      -(OneVariable.dw * basisGen .anti (0 : Fin 1)) :=
    eq_neg_of_add_eq_zero_left (gen_swap .anti .hol _ _)
  rw [hswap, map_neg]
  change -(realize 2 (gen .hol (Pi.single 0 1) * gen .anti (Pi.single 0 1)) ![sc u, sc v]) = _
  rw [show Pi.single (0 : Fin 1) (1 : ℂ) = ANNS.ChapterIII.OneOne.e 0 from rfl,
    ANNS.ChapterIII.Bidegree.Frame.realize_two, ANNS.ChapterIII.NormalCoordinates.basic_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem cancellation (c u v a : ℂ) (hc : c ≠ 0) :
    (-a / (Complex.normSq c : ℂ)) * (conj (u * c) * (v * c) - conj (v * c) * (u * c)) =
      -a * (conj u * v - conj v * u) := by
  rw [Complex.normSq_eq_conj_mul_self]
  have hc' : conj c ≠ 0 := (map_ne_zero _).mpr hc
  simp only [map_mul]
  field_simp

private theorem tangent_affine (z u : ℂ) :
    tangentCoordChange 𝓘(ℂ,ℂ) (↑z : RiemannSphere) origin (↑z : RiemannSphere) u = u := by
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, id_comp,
    chartAt_coe, modelWithCornersSelf_coe_symm, Function.comp_id, show origin = (↑(0 : ℂ) : RiemannSphere) from rfl]
  have h : (affine ∘ affine.symm) = id := by
    funext w
    simp [affine_symm]
  rw [h, fderiv_id]
  rfl

/-- The typed form associated with the displayed density has the stated point values. -/
theorem typedLogForm_value (τ : closedDolbeaultForms (trivialData ℂ RiemannSphere sc) 1 1)
    (χ : ℝ → ℝ)
    (ha : ∀ (z : ℂ) (i : Fin 1), Form.point τ.val
        (ScalarForm.display (chartDisplay RiemannSphere sc origin ⊤)) (↑z : RiemannSphere) i =
          (-((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) / (Complex.normSq (sc 1 0) : ℂ)) •
            (Bidegree.basisGen .anti (0 : Fin 1) * OneVariable.dw))
    (z u v : ℂ) :
    (formEquiv sc 1 1 τ.val).val.val (↑z : RiemannSphere) ![u,v] =
      -((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) * (conj u * v - conj v * u) := by
  change value sc τ.val (↑z : RiemannSphere) ![u,v] = _
  have hx : (↑z : RiemannSphere) ∈ (chartAt ℂ origin).source := by
    rw [show origin = (↑(0 : ℂ) : RiemannSphere) from rfl, chartAt_coe]
    simpa only [chartAt_coe] using (mem_chart_source ℂ (↑z : RiemannSphere))
  rw [value_eq sc τ.val hx (show (↑z : RiemannSphere) ∈ (⊤ : Opens RiemannSphere) from trivial),
    point_value sc τ χ ha z]
  simp only [tangent_affine, map_smul, smul_apply, smul_eq_mul]
  have hw : (fun i : Fin 2 ↦ sc (![u,v] i)) = ![sc u,sc v] := by
    funext i
    fin_cases i <;> rfl
  rw [hw, realize_density_general, coordinate_scale sc u, coordinate_scale sc v]
  exact cancellation _ u v _ (PlaneResidue.apply_one_ne_zero sc)

/-- A scalar form that vanishes in every display at infinity has zero typed value there. -/
theorem typedLogForm_infinity
    (τ : closedDolbeaultForms (trivialData ℂ RiemannSphere sc) 1 1)
    (hInf : ∀ (a : (trivialData ℂ RiemannSphere sc).Display),
      infinity ∈ a.base → ∀ i, Form.point τ.val a infinity i = 0) :
    (formEquiv sc 1 1 τ.val).val.val infinity = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change value sc τ.val infinity v = 0
  unfold value
  rw [hInf (pointDisplay sc infinity)
    (mem_pointDisplay sc (mem_chart_source ℂ infinity)) 0, map_zero]
  rfl

end ComplexGeometry.RiemannSphere
