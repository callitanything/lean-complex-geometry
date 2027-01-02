module

public import ComplexGeometryHRR.IntegerRelative
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import AtiyahSinger.Topology.ComplexOrientationClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

open CategoryTheory AtiyahSinger Module
namespace IndexInterop
noncomputable section

def planeOrientation : Orientation ℝ ℂ (Fin 2) :=
  Orientation.reindex ℝ ℂ (finCongr (by rw [finrank_self, mul_one])) (TauCeti.complexOrientation ℂ)

abbrev LiftPlane := ULift.{0} ℂ

def downPlane : LiftPlane ≃L[ℝ] ℂ := ContinuousLinearEquiv.ulift

theorem dim_lift : finrank ℝ LiftPlane = 2 :=
  downPlane.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex

def liftedOrientation : Orientation ℝ LiftPlane (Fin 2) :=
  planeOrientation.map _ downPlane.symm.toLinearEquiv

def planeGenerator : relativeSingularCohomology ℤ ({0}ᶜ : Set LiftPlane) 2 :=
  (integerIso Linear.preadditiveIntLinear ({0}ᶜ : Set LiftPlane) 2).hom
    (liftedOrientation.localCohomologyClass dim_lift)

theorem generator_transport {P Q : ModuleCat.{0} ℤ} (I : P ≅ Q) (y : P)
    (h : Submodule.span ℤ {y} = ⊤) (x : Q) :
    ∃ k : ℤ, k • I.hom y = x := by
  have hm : I.inv x ∈ Submodule.span ℤ {y} := by rw [h]; exact Submodule.mem_top
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨k, (map_zsmul I.hom.hom k y).symm.trans ?_⟩
  have hw : k • y = I.inv x := (int_smul_eq_zsmul P.isModule k y).symm.trans hk
  exact (congrArg I.hom.hom hw).trans (Iso.inv_hom_id_apply I x)

theorem plane_generator_spans (x : relativeSingularCohomology ℤ ({0}ᶜ : Set LiftPlane) 2) :
    ∃ k : ℤ, k • planeGenerator = x :=
  generator_transport (integerIso Linear.preadditiveIntLinear ({0}ᶜ : Set LiftPlane) 2)
    (liftedOrientation.localCohomologyClass dim_lift)
    (liftedOrientation.span_localCohomologyClass dim_lift) x

/-- The integer satisfying `lineSign • planeGenerator = complexOrientationClass`. -/
def lineSign : ℤ :=
  Classical.choose (plane_generator_spans complexOrientationClass.{0})

theorem line_generator :
    lineSign • planeGenerator = complexOrientationClass.{0} :=
  Classical.choose_spec (plane_generator_spans complexOrientationClass.{0})

theorem line_sign_unit : IsUnit lineSign := by
  obtain ⟨k,hk⟩ := complexOrientationClass_is_generator.{0}.2 planeGenerator
  change k • complexOrientationClass.{0} = planeGenerator at hk
  have he : lineSign * k = 1 := by
    apply complexOrientationClass_is_generator.{0}.1
    change (lineSign * k) • complexOrientationClass = (1:ℤ) • complexOrientationClass
    rw [mul_smul, hk, one_smul]
    exact line_generator
  exact ⟨⟨lineSign, k, he, (mul_comm _ _).trans he⟩, rfl⟩

theorem line_sign_sq : lineSign ^ 2 = 1 := by
  have h := Int.isUnit_iff_abs_eq.mp line_sign_unit
  rw [← sq_abs, h, one_pow]

end
end IndexInterop
