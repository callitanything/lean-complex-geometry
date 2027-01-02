module

import ComplexGeometry.Curve.Chern.PointLogSingular
public import ComplexGeometry.Curve.Orientation.PointForm
public import ComplexGeometry.LineBundle.Chern.Periods
public import ComplexGeometry.Manifold.OneForm.Cohomology.LogPeriods
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.Metrizable
public import ComplexGeometry.Curve.Point.Divisor
import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamConnecting

/-!
# Periods of the form concentrated near a point

The period of the form on every homology class of degree two is the value of the first
Chern class of the line of the point. The de Rham and the singular connecting maps are
evaluated on the same boundary, so the comparison fixes all signs.
-/

@[expose] public noncomputable section

open Function IsManifold Metric Set TopologicalSpace
open scoped Manifold ContDiff Topology Simplicial TauCeti.ComplexManifold

namespace ComplexGeometry.CurveOrientation

open ANNS.AlgebraicTopology ANNS.LineClass ResidueTrace Singular TauCeti TauCeti.RiemannSurface

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {p : B}

namespace CoordinateRadius

variable (c : CoordinateRadius p)

/-- The punctured coordinate disc. -/
abbrev punctured : Opens B := coordinateDisc p c.radius ⊓ pointComplement p

/-- The centered coordinate on the punctured disc. -/
def coordinate : C(c.punctured, ℂ) :=
  ⟨fun x ↦ curveParameter p x.val,
    ((contMDiffOn_curveParameter p).continuousOn.comp_continuous continuous_subtypeVal
      fun x ↦ x.property.1.1)⟩

theorem holomorphic_coordinate : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ c.coordinate :=
  (contMDiffOn_curveParameter p).comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property.1.1

theorem smooth_coordinate : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c.coordinate :=
  contMDiff_real c.holomorphic_coordinate

theorem coordinate_ne_zero (x : c.punctured) : c.coordinate x ≠ 0 :=
  (curveParameter_eq_zero_iff x.property.1.1).not.mpr x.property.2

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem pathConnected_punctured : PathConnectedSpace c.punctured := by
  refine isPathConnected_iff_pathConnectedSpace.mp (?_ : IsPathConnected (c.punctured : Set B))
  have hs : ball (chartAt ℂ p p) c.radius ⊆ (chartAt ℂ p).target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [c.pos]))).trans
      c.subset
  have hi := (TauCeti.isPathConnected_ball_sdiff_singleton
    (by rw [Complex.rank_real_complex]; norm_num) (chartAt ℂ p p) c.pos).image'
    ((chartAt ℂ p).continuousOn_symm.mono (sdiff_subset.trans hs))
  convert hi using 1
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨chartAt ℂ p x, ⟨hx.2, fun h ↦ hp ((chartAt ℂ p).injOn hx.1 (mem_chart_source ℂ p) h)⟩,
      (chartAt ℂ p).left_inv hx.1⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    have ht := hs hz
    refine ⟨⟨(chartAt ℂ p).map_target ht, ?_⟩, fun h ↦ hn ?_⟩
    · change chartAt ℂ p ((chartAt ℂ p).symm z) ∈ ball (chartAt ℂ p p) c.radius
      rwa [(chartAt ℂ p).right_inv ht]
    · rw [← (chartAt ℂ p).right_inv ht]
      exact congrArg (chartAt ℂ p) h

variable [CompactSpace B]

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem sigmaCompact_punctured : SigmaCompactSpace c.punctured :=
  TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ,ℂ) _

/-- The closed covector field of the logarithmic form. -/
def logCovector : closedOneForms ℂ c.punctured :=
  (closedOneFormEquiv ℂ c.punctured).symm c.puncturedForm

omit [CompactSpace B] in
theorem logCovector_eq : c.logCovector.val = windingForm c.coordinate := by
  funext x
  ext v
  have h : c.logCovector.val x v = c.puncturedForm.val.val x fun _ ↦ v := by
    have he := congrArg (fun q : closedForms 𝓘(ℝ,ℂ) c.punctured 1 ↦ q.val.val x fun _ ↦ v)
      ((closedOneFormEquiv ℂ c.punctured).apply_symm_apply c.puncturedForm)
    exact he
  rw [h, c.puncturedForm_apply, windingForm_apply]
  have h₁ : mvfderiv 𝓘(ℝ,ℂ) c.coordinate x v = mvfderiv 𝓘(ℂ) c.coordinate x v :=
    mfderiv_real_apply (c.holomorphic_coordinate x) v
  have hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) x.val :=
    ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ∞) (x := p) x.val x.property.1.1).contMDiffAt
      ((chartAt ℂ p).open_source.mem_nhds x.property.1.1)).mdifferentiableAt (by simp)
  have h₂ : mvfderiv 𝓘(ℂ) c.coordinate x v = mvfderiv 𝓘(ℂ) (chartAt ℂ p) x.val v := by
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (curveParameter p) x.val :=
      hs.sub mdifferentiableAt_const
    have he := mvfderiv_comp x hd
      ((contMDiff_subtypeVal (I := 𝓘(ℂ)) (n := 1) x).mdifferentiableAt one_ne_zero)
    have hv : mvfderiv 𝓘(ℂ) (curveParameter p) x.val = mvfderiv 𝓘(ℂ) (chartAt ℂ p) x.val := by
      refine (mvfderiv_sub hs mdifferentiableAt_const).trans ?_
      rw [mvfderiv_const, sub_zero]
    refine (DFunLike.congr_fun he v).trans ?_
    exact (congrArg (fun q : ℂ →L[ℂ] ℂ ↦ q (mfderiv 𝓘(ℂ) 𝓘(ℂ) Subtype.val x v)) hv).trans
      (congrArg (mvfderiv 𝓘(ℂ) (chartAt ℂ p) x.val)
        (Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℂ)) x v))
  rw [h₁, h₂]
  rfl

/-- The period of the form is the value of the first Chern class of the line of the point. -/
theorem period_pointForm (u : IntegralHomology B 2) :
    deRhamPeriodEquiv ℂ B 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 c.pointForm) u =
      ((CurveDivisor.line (CurveDivisor.point p)).chernPeriods u : ℝ) := by
  have := c.pathConnected_punctured
  have := c.sigmaCompact_punctured
  have hcover := coordinateDisc_sup_pointComplement (p := p) c.pos
  rw [deRhamPeriodEquiv_of_primitives hcover c.puncturedForm c.discForm c.complementForm
    c.difference c.pointForm c.exists_form.choose_spec.1 c.exists_form.choose_spec.2]
  have h := deRhamPeriodEquiv_log c.coordinate c.smooth_coordinate c.coordinate_ne_zero
    c.logCovector c.logCovector_eq (homologyBoundary (coordinateDisc p c.radius).isOpen
      (pointComplement p).isOpen (coe_union_eq_univ_of_sup_eq_top hcover) 1 u)
  rw [firstDeRhamFormEquiv_mk] at h
  have hl : closedOneFormEquiv ℂ c.punctured c.logCovector = c.puncturedForm :=
    LinearEquiv.apply_symm_apply _ _
  rw [hl] at h
  refine h.trans (congrArg (Int.cast : ℤ → ℝ) ?_)
  obtain ⟨z, hz, hzD, hzV⟩ := CurveDivisor.exists_point_cocycle p
    (coordinateDisc p c.radius).isOpen ⟨mem_chart_source ℂ p, mem_ball_self c.pos⟩
      fun x hx ↦ hx.1
  change _ = evalSingular B ℤ 2 (CurveDivisor.line (CurveDivisor.point p)).firstChern u
  rw [hz]
  exact (evalSingular_homologyBoundary (coordinateDisc p c.radius).isOpen
    (pointComplement p).isOpen (coe_union_eq_univ_of_sup_eq_top hcover) z hzV
      (Winding.cochain (curveParameter p)) hzD
        (Winding.cocycle c.coordinate c.coordinate_ne_zero) (fun _ ↦ rfl) u).symm

end CoordinateRadius

end ComplexGeometry.CurveOrientation
