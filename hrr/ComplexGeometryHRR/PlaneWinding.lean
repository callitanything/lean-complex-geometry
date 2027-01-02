module

public import ComplexGeometryHRR.TriangleWinding
public import ComplexGeometry.Topology.Orientation.Curve.ChartBoundary
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import ComplexGeometry.Curve.Chern.PointChernEvaluation

@[expose] public section

open CategoryTheory TauCeti ComplexGeometry ComplexGeometry.Singular
namespace IndexInterop
noncomputable section

abbrev basePair := TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
def modelCycle : (basePair.singularHomology integerCoefficients.{0} 2 : ModuleCat.{0} ℤ) :=
  (Complex.orientation.localOrientation Complex.finrank_real_complex).val

def planeCycle : (planePair.singularHomology integerCoefficients.{0} 2 : ModuleCat.{0} ℤ) :=
  (liftedOrientation.localOrientation dim_lift).val

theorem on_model :
    TopPair.singularHomologyMap downPlane.complZeroPairIso.hom
      integerCoefficients.{0} 2 planeCycle = modelCycle := by
  have h := Orientation.localOrientation_map downPlane liftedOrientation dim_lift
    Complex.finrank_real_complex
  have hw : liftedOrientation.map _ downPlane.toLinearEquiv = Complex.orientation := by
    rw [liftedOrientation, ← Orientation.map_trans]
    simpa using (show planeOrientation = Complex.orientation from reindex_complexOrientation_complex)
  rw [hw] at h
  have h' := congrArg Subtype.val h.symm
  rw [LocalOrientation.coe_map] at h'
  exact h'

abbrev nonzero := ({0}ᶜ : Set ℂ)

theorem period_on_model :
    Winding.periods (ContinuousMap.subtypeVal nonzero) (fun z ↦ z.property)
      (basePair.singularHomologyδ integerCoefficients.{0} 2 1 rfl modelCycle) = -1 := by
  let g := (complSingletonHomotopyEquivSphere (0 : ℂ)).toFun
  have hg (x : nonzero) : (g x).val = ‖x.val‖⁻¹ • x.val := by
    simp only [g, coe_complSingletonHomotopyEquivSphere_apply, sub_zero]
  have h := chartBoundary_localOrientation (OpenPartialHomeomorph.refl ℂ)
    (OpenPartialHomeomorph.mem_refl_source (0 : ℂ))
  rw [← Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl,
    chartBoundary_hom, singularHomologyComplSingletonIsoOfChart_refl, Iso.refl_hom] at h
  erw [Category.id_comp, ConcreteCategory.comp_apply] at h
  refine (Winding.circlePeriods_map (ContinuousMap.subtypeVal nonzero)
    (fun z ↦ z.property) g hg _).symm.trans ?_
  refine (congrArg Winding.circlePeriods h).trans ?_
  exact (map_neg Winding.circlePeriods positiveTurn).trans
    (congrArg Neg.neg Winding.circlePeriods_positiveTurn)

theorem plane_winding : boundaryTurn planeCycle = -1 := by
  let f := downPlane.complZeroPairIso.hom
  let g := (TopPair.Hom.snd f).hom
  have h := ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality
    (R := integerCoefficients.{0}) f 2 1 rfl) planeCycle
  let u := planePair.singularHomologyδ integerCoefficients.{0} 2 1 rfl planeCycle
  have hm : FirstHomology.map g u =
      basePair.singularHomologyδ integerCoefficients.{0} 2 1 rfl modelCycle :=
    h.trans (congrArg (basePair.singularHomologyδ integerCoefficients.{0} 2 1 rfl) on_model)
  have hcomp : (ContinuousMap.subtypeVal nonzero).comp g = toComplex := by
    ext z
    change (TopPair.Hom.snd downPlane.complZeroPairIso.hom z).val = z.val.down
    erw [ContinuousLinearEquiv.complZeroPairIso_hom, TopPair.ofSubsetMap_snd_apply]
    rfl
  have hp := Winding.periods_map (ContinuousMap.subtypeVal nonzero) (fun z ↦ z.property) g u
  have hp' : Winding.periods (ContinuousMap.subtypeVal nonzero) (fun z ↦ z.property)
      (FirstHomology.map g u) = Winding.periods toComplex toComplex_ne u := by
    simpa only [hcomp] using hp
  refine hp'.symm.trans ?_
  rw [hm]
  exact period_on_model

theorem triangle_opposite : triangleClass = -planeCycle := by
  obtain ⟨m, hm⟩ := ((isLocalOrientation_iff 0 2 _).mp
    (liftedOrientation.localOrientation dim_lift).property) triangleClass
  change m • planeCycle = triangleClass at hm
  have h := congrArg boundaryTurn hm
  rw [map_zsmul, plane_winding, triangle_winding, zsmul_eq_mul, mul_neg_one] at h
  have h' : m = -1 := neg_eq_iff_eq_neg.mp h
  rw [← hm, h', neg_one_zsmul]

end
end IndexInterop
