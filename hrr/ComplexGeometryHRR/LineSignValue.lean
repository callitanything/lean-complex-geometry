module

public import ComplexGeometryHRR.PlaneWinding
public import ComplexGeometryHRR.RelativeDuality

@[expose] public section

open CategoryTheory AtiyahSinger ComplexGeometry.Singular
namespace IndexInterop
noncomputable section

theorem plane_evaluation : complexOrientationEvaluation planeGenerator = -1 := by
  unfold complexOrientationEvaluation
  refine (congrArg ULift.down (relativeSingularCapProduct_augmentation ℤ deletedPlane 2
    planeGenerator complexOrientationCycle)).trans ?_
  have h := integral_duality Linear.preadditiveIntLinear deletedPlane 2
    complexOrientationCycle (liftedOrientation.localCohomologyClass dim_lift)
  refine (congrArg ULift.down h).trans ?_
  change ((planePair.singularKronecker ℤ 2 (liftedOrientation.localCohomologyClass dim_lift)).hom
    triangleClass).down = -1
  rw [triangle_opposite]
  have hn : -planeCycle = (-1 : ℤ) • planeCycle := (neg_one_zsmul _).symm
  rw [hn]
  exact liftedOrientation.kronecker_localCohomologyClass_zsmul dim_lift (-1)

/-- The sign `lineSign` is `-1`. By `line_generator` it is the integer with
`lineSign • planeGenerator = complexOrientationClass`, so the two generators of the cohomology of
the plane relative to the punctured plane are negatives of each other. -/
theorem line_sign_value : lineSign = -1 := by
  rcases Int.isUnit_iff.mp line_sign_unit with h | h
  · have hg := line_generator
    rw [h, one_smul] at hg
    have he := plane_evaluation
    rw [hg, complexOrientationClass_evaluation] at he
    exact absurd he (by decide)
  · exact h

theorem plane_generator_value : planeGenerator = -complexOrientationClass.{0} := by
  have h := line_generator
  rw [line_sign_value, neg_one_zsmul] at h
  exact neg_eq_iff_eq_neg.mp h

end
end IndexInterop
