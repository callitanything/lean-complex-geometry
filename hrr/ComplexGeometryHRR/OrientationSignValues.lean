module

public import ComplexGeometryHRR.CocycleChern
public import ComplexGeometryHRR.LineSignValue
public import ComplexGeometryHRR.SurfaceOrientationComparison
public import ComplexGeometryHRR.IntegralComparison

@[expose] public section

/-!
# The common sign in complex dimension one and two

The sign between the two generators of local homology is `-1` in complex dimension one and `1` in
complex dimension two. The first value comes from the winding number of a triangle. The second
comes from the comparison for surfaces, which is normalized by Riemann–Roch on the projective
plane and its blowup at a point. The theorem on the top Chern number does not use these values.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle CategoryTheory Module TauCeti
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.DolbeaultRealAtlas
open ComplexGeometry.Singular
open scoped ContDiff Manifold

/-- The sign on complex lines is the one of the comparison of first Chern classes. -/
theorem orientationSign_eq_lineSign : orientationSign 1 = lineSign := by
  let b := Complex.basisOneI.map (ULift.moduleEquiv : LiftPlane ≃ₗ[ℝ] ℂ).symm
  have ho : liftedOrientation = b.orientation := by
    rw [liftedOrientation, planeOrientation, reindex_complexOrientation_complex,
      Complex.orientation, Basis.orientation_map]
    rfl
  have hc : complexOrientationClass.{0} = realOrientationClass b b.orientation := by
    apply (existsUnique_realOrientationClass b b.orientation).unique
    · have hn := complexOrientationClass_evaluation.{0}
      unfold complexOrientationEvaluation at hn
      rw [complexOrientationCycle_eq_realOrientationCycle] at hn
      exact hn
    · exact realOrientationClass_evaluation b b.orientation
  have h₁ : planeGenerator = orientationSign 1 • realOrientationClass b b.orientation := by
    rw [← ho]
    exact realOrientationClass_eq_sign (m := 1) b liftedOrientation dim_lift
  have h₂ : (lineSign * orientationSign 1) • realOrientationClass b b.orientation =
      (1 : ℤ) • realOrientationClass b b.orientation :=
    (mul_smul _ _ _).trans ((congrArg (lineSign • ·) h₁).symm.trans
      (line_generator.trans (hc.trans (one_smul ℤ _).symm)))
  have h₃ : lineSign * orientationSign 1 = 1 :=
    (realOrientationClass_is_generator b b.orientation).1 h₂
  have h₄ := orientationSign_sq 1
  calc orientationSign 1 = (lineSign * orientationSign 1) * orientationSign 1 := by rw [h₃, one_mul]
    _ = lineSign * orientationSign 1 ^ 2 := by ring
    _ = lineSign := by rw [h₄, mul_one]

/-- In complex dimension one the two generators are opposite. -/
theorem orientationSign_curve : orientationSign 1 = -1 :=
  orientationSign_eq_lineSign.trans line_sign_value

/-- A point of a surface at which both comparisons of the local generators apply. -/
theorem orientationSign_surface_of_point {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] (d : finrank ℂ E = 2) (e : E ≃L[ℂ] (Fin 2 → ℂ)) (x : X) :
    orientationSign 3 = 1 := by
  let b := pure E X e
  let := charted b
  let G := asGenerator (complexFundamentalOrientation X (r := 1) d)
    (real_dimension_of_complex (r := 1) d) x
  have h₁ : (interleavedOrientation b).localGenerator x 1 = orientationSign 3 • G 1 :=
    chart_orientationSign (m := 3) (coord b x) (mem b x) _ _
      (interleaved_orientation_chart b x x (mem b x)) (complexFundamentalOrientation X (r := 1) d x)
      (asGenerator_one (complexFundamentalOrientation X (r := 1) d)
        (real_dimension_of_complex (r := 1) d) x)
      (modelChart_complexFundamentalOrientation (r := 1) d x (realCoordinates E e)
        (map_realCoordinates e d) (coord b x) (coord_pure e X x) (mem b x))
  have h₂ : (interleavedOrientation b).localGenerator x 1 = G 1 := surface_generator_eq d e x
  have h : G (orientationSign 3 • 1) = G 1 :=
    (map_zsmul G (orientationSign 3) 1).trans (h₁.symm.trans h₂)
  have h' := G.injective h
  rwa [smul_eq_mul, mul_one] at h'

/-- In complex dimension two the two generators agree. -/
theorem orientationSign_surface : orientationSign 3 = 1 :=
  orientationSign_surface_of_point (E := Fin 2 → ℂ) (X := Fin 2 → ℂ) (by simp) (.refl ℂ _) 0

end IndexInterop
