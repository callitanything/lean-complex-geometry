module

public import ComplexGeometryHRR.GeneratorPair
public import ComplexGeometryHRR.SurfaceLocalMaps
public import AtiyahSinger.Topology.LocalHomologyChart
public import ComplexGeometryHRR.PlaneSign
public import ComplexGeometryHRR.RelativeDuality
public import AtiyahSinger.Topology.RealOrientationClass
public import AtiyahSinger.Topology.RelativeEvaluationRationalization
public import ComplexGeometry.Surface.Orientation.Coordinates
public import ComplexGeometry.Topology.Cohomology.Evaluation.CochainNaturality
public import ComplexGeometry.Topology.Covering.Components.FundamentalIndex
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation

@[expose] public section

/-!
# The sign between two generators of local homology

The index library and TauCeti both choose a generator of the local homology of an oriented real
vector space. In each positive dimension the two generators differ by one sign, for every space and
every orientation.
-/

noncomputable section
namespace IndexInterop

open CategoryTheory AtiyahSinger TauCeti Module
open ComplexGeometry.Singular

variable (m : ℕ)

local notation "W" => EuclideanSpace ℝ (Fin (m + 1))

theorem finrank_signModel : finrank ℝ W = m + 1 := by simp

/-- The standard basis of the Euclidean model. -/
abbrev signBasis : Basis (Fin (m + 1)) ℝ W := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis

/-- The generator of local homology that TauCeti chooses for the standard orientation. -/
abbrev signGenerator := (signBasis m).orientation.localOrientation (finrank_signModel m)

/-- The sign that relates the generators of local homology chosen by the index library and by
TauCeti, in real dimension `m + 1`. In complex dimension `n ≥ 1` the argument is `2 * n - 1`. -/
def orientationSign : ℤ :=
  ((signGenerator m).property.linearEquiv (localIso (finrank_signModel m) (0 : W))).symm
    ((relativeHomologyIso ℤ ({0}ᶜ : Set W) (m + 1)).hom
      (realOrientationCycle (signBasis m) (signBasis m).orientation))

theorem orientationSign_model :
    (relativeHomologyIso ℤ ({0}ᶜ : Set W) (m + 1)).hom
      (realOrientationCycle (signBasis m) (signBasis m).orientation) =
        orientationSign m • (signGenerator m).val := by
  rw [← (signGenerator m).property.linearEquiv_apply (localIso (finrank_signModel m) (0 : W))]
  exact (((signGenerator m).property.linearEquiv
    (localIso (finrank_signModel m) (0 : W))).apply_symm_apply _).symm

variable {m} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In every oriented real vector space the two generators differ by the same sign. -/
theorem realOrientationCycle_eq_sign (b : Basis (Fin (m + 1)) ℝ V)
    (o : Orientation ℝ V (Fin (m + 1))) (hV : finrank ℝ V = m + 1) :
    (relativeHomologyIso ℤ ({0}ᶜ : Set V) (m + 1)).hom (realOrientationCycle b o) =
      orientationSign m • (o.localOrientation hV).val := by
  classical
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let c := b.adjustToOrientation o
  have hc : c.orientation = o := b.orientation_adjustToOrientation o
  let e : W ≃L[ℝ] V := ((signBasis m).equiv c (Equiv.refl _)).toContinuousLinearEquiv
  have he : (signBasis m).map e.toLinearEquiv = c := by
    ext i
    simp [e]
  have ho : Orientation.map (Fin (m + 1)) e.toLinearEquiv (signBasis m).orientation = o := by
    rw [← Basis.orientation_map, he, hc]
  have h := realOrientationCycle_map (signBasis m) (signBasis m).orientation e
  rw [he, ho, realOrientationCycle_basis_independent c b o] at h
  have hz : (⟨e, e.continuous⟩ : C(W, V)) ⁻¹' {0} ⊆ {0} := fun _ hx ↦
    e.map_eq_zero_iff.mp hx
  have hn := local_natural (⟨e, e.continuous⟩ : C(W, V)) hz (m + 1)
    (realOrientationCycle (signBasis m) (signBasis m).orientation)
  rw [orientationSign_model, map_zsmul] at hn
  rw [← h]
  refine hn.trans (congrArg (orientationSign m • ·) ?_)
  have hl := congrArg Subtype.val
    (Orientation.localOrientation_map e (signBasis m).orientation (finrank_signModel m) hV)
  rw [ho, LocalOrientation.coe_map, ContinuousLinearEquiv.complZeroPairIso_hom] at hl
  rw [localHomologyMap_def]
  exact hl.symm

/-- Evaluation of a multiple of a class. -/
theorem evaluation_zsmul (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (k : ℤ)
    (a : ((singularCochainDualFunctor ℤ).obj (Opposite.op C)).homology n) (z : C.homology n) :
    (singularCochainHomologyEvaluation ℤ C n (k • a) z).down =
      k * (singularCochainHomologyEvaluation ℤ C n a z).down := by
  let F : ((singularCochainDualFunctor ℤ).obj (Opposite.op C)).homology n →+ ℤ :=
    { toFun a := (singularCochainHomologyEvaluation ℤ C n a z).down
      map_zero' := congrArg (fun f ↦ (f z).down)
        (map_zero (singularCochainHomologyEvaluation ℤ C n))
      map_add' a b := congrArg (fun f ↦ (f z).down)
        (map_add (singularCochainHomologyEvaluation ℤ C n) a b) }
  exact (map_zsmul F k a).trans (smul_eq_mul k _)

/-- The generators of local cohomology differ by the same sign. -/
theorem realOrientationClass_eq_sign (b : Basis (Fin (m + 1)) ℝ V)
    (o : Orientation ℝ V (Fin (m + 1))) (hV : finrank ℝ V = m + 1) :
    (integerIso Linear.preadditiveIntLinear ({0}ᶜ : Set V) (m + 1)).hom
        (o.localCohomologyClass hV) = orientationSign m • realOrientationClass b o := by
  obtain ⟨k, hk⟩ := (realOrientationClass_is_generator b o).2
    ((integerIso Linear.preadditiveIntLinear ({0}ᶜ : Set V) (m + 1)).hom
      (o.localCohomologyClass hV))
  have h₁ := (congrArg ULift.down (integral_duality Linear.preadditiveIntLinear ({0}ᶜ : Set V)
    (m + 1) (realOrientationCycle b o) (o.localCohomologyClass hV))).trans
      ((congrArg (fun z ↦ (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularKronecker ℤ
        (m + 1) (o.localCohomologyClass hV)).hom z).down) (realOrientationCycle_eq_sign b o hV)).trans
          (o.kronecker_localCohomologyClass_zsmul hV _))
  have h₂ := (congrArg ULift.down (relativeSingularCapProduct_augmentation ℤ _ _
    (realOrientationClass b o) (realOrientationCycle b o))).symm.trans
      (realOrientationClass_evaluation b o)
  have h₃ := evaluation_zsmul (relativeSingularChains ℤ ({0}ᶜ : Set V)) (m + 1) k
    (realOrientationClass b o) (realOrientationCycle b o)
  have hs : k = orientationSign m := by
    refine Eq.trans ?_ ((congrArg (fun a ↦ (singularCochainHomologyEvaluation ℤ
      (relativeSingularChains ℤ ({0}ᶜ : Set V)) (m + 1) a (realOrientationCycle b o)).down)
        hk).trans h₁)
    exact ((h₃.trans (congrArg (k * ·) h₂)).trans (mul_one k)).symm
  rw [← hs]
  exact hk.symm

theorem isUnit_orientationSign (m : ℕ) : IsUnit (orientationSign m) := by
  let b := signBasis m
  let hW := finrank_signModel m
  let I := integerIso Linear.preadditiveIntLinear ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (m + 1)
  obtain ⟨k, hk⟩ := generator_transport I (b.orientation.localCohomologyClass hW)
    (b.orientation.span_localCohomologyClass hW) (realOrientationClass b b.orientation)
  have h : (k * orientationSign m) • realOrientationClass b b.orientation =
      (1 : ℤ) • realOrientationClass b b.orientation := by
    rw [mul_smul, ← realOrientationClass_eq_sign b b.orientation hW, one_smul]
    exact hk
  exact .of_mul_eq_one_right _ ((realOrientationClass_is_generator b b.orientation).1 h)

theorem orientationSign_sq (m : ℕ) : orientationSign m ^ 2 = 1 := by
  rw [← sq_abs, Int.isUnit_iff_abs_eq.mp (isUnit_orientationSign m), one_pow]

end IndexInterop
