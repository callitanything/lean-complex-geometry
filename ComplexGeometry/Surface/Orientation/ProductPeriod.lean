module

public import ComplexGeometry.Surface.Intersection.Pairing.DeRham
public import ComplexGeometry.Surface.Orientation.TopPeriod
public import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
public import ComplexGeometry.Curve.Orientation.Period
public import ComplexGeometry.Curve.Degree.SimpleZerosDegree
public import ComplexGeometry.Manifold.Product.InclusionDifferential
public import ComplexGeometry.LineBundle.Morphism.CompositionDifferential
public import Mathlib.MeasureTheory.Integral.Prod
public import ComplexGeometry.Manifold.OneForm.Cohomology.RealDeRhamClass
public import ComplexGeometry.Surface.Period.Pointwise.Integral
import ComplexGeometry.Curve.Orientation.PointPeriod
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Surface.Period.Pointwise.Orientation
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
public import ComplexGeometry.Topology.Cohomology.Real.ScalarCup

/-!
# Periods of four-forms on the fundamental class

The factor between the integral of a closed four-form and its period on the fundamental class is
found on the product of two projective lines. The product of the two pullbacks of a two-form with
integral one has integral one, and its period is the intersection number of two fibers.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open TauCeti TopologicalSpace Filter Set Module Singular SurfaceAnalysis.Pointwise MeasureTheory
open CurveOrientation
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold RiemannSphere

attribute [local instance] productCharts
-- On the model space itself the identity chart is used.
attribute [local instance 2000] chartedSpaceSelf

section Chart

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y] [IsManifold 𝓘(ℂ, ℂ × ℂ) 1 Y]

/-- The real basis of the plane. -/
private def planeBasis : Basis (Fin 4) ℝ (ℂ × ℂ) := realBasis (Basis.finTwoProd ℂ)

private theorem planeBasis_apply :
    ⇑planeBasis = ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] := by
  rw [planeBasis, realBasis_apply]
  funext i
  fin_cases i <;> simp

private theorem finrank_complex_prod : finrank ℂ (ℂ × ℂ) = 2 := by simp

private theorem addHaar_planeBasis : planeBasis.addHaar = (volume : Measure (ℂ × ℂ)) := by
  have h : planeBasis = (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv := by
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    rw [planeBasis_apply, Basis.reindex_apply]
    fin_cases i
    · change _ = (Complex.basisOneI.prod Complex.basisOneI) (Sum.inl 0)
      simp
    · change _ = (Complex.basisOneI.prod Complex.basisOneI) (Sum.inl 1)
      simp
    · change _ = (Complex.basisOneI.prod Complex.basisOneI) (Sum.inr 0)
      simp
    · change _ = (Complex.basisOneI.prod Complex.basisOneI) (Sum.inr 1)
      simp
  rw [h, Basis.addHaar_reindex, Basis.prod_addHaar, Complex.addHaar_basisOneI]
  rfl

private theorem surfaceOrientation_eq_mk :
    surfaceOrientation (ℂ × ℂ) Y finrank_complex_prod =
      Manifold.Orientation.mk (Manifold.OrientationLift.ofHasGroupoid planeBasis.orientation
        (by simp [finrank_prod, finrank_real_of_complex])) := by
  ext x
  rw [orientation_at, Manifold.Orientation.orientationAt_mk,
    Manifold.OrientationLift.orientationAt_ofHasGroupoid, planeBasis,
    realBasis_orientation _ (by simp)]

/-- The integral of a four-form supported in a chart. -/
private theorem integral_eq_integral_chart {φ : RoughForm 𝓘(ℝ, ℂ × ℂ) Y ℝ 4}
    (hφ : IsSmoothForm 𝓘(ℝ, ℂ × ℂ) 0 φ)
    (hc : IsCompact (_root_.tsupport (α := (ℂ × ℂ) [⋀^Fin 4]→L[ℝ] ℝ) φ)) (p : Y)
    (hs : _root_.tsupport (α := (ℂ × ℂ) [⋀^Fin 4]→L[ℝ] ℝ) φ ⊆ (chartAt (ℂ × ℂ) p).source) :
    integralTopForm (surfaceOrientation (ℂ × ℂ) Y finrank_complex_prod) φ =
      ∫ z, (chartAt (ℂ × ℂ) p).target.indicator (fun z ↦ φ.inChartAt p z planeBasis) z := by
  have hσ : ∀ x : Y, (Manifold.OrientationLift.ofHasGroupoid (I := 𝓘(ℝ, ℂ × ℂ)) (M := Y)
      planeBasis.orientation (by simp [finrank_prod, finrank_real_of_complex])).signAt p x = 1 :=
    fun x ↦ by
      by_cases hx : x ∈ (chartAt (ℂ × ℂ) p).source
      · rw [Manifold.OrientationLift.signAt_of_mem _ hx]
        exact Manifold.OrientationLift.ofHasGroupoid_sign _ _ _ _
      · exact Manifold.OrientationLift.signAt_of_notMem _ hx
  rw [surfaceOrientation_eq_mk,
    integralTopForm_eq_chartIntegral _ φ (hφ.integrableTopForm hc planeBasis) p
      (by simpa only [extChartAt_source] using hs),
    Manifold.OrientationLift.chartIntegral_eq_const_mul_unsigned _ φ planeBasis p 1
      fun x _ ↦ hσ x,
    Manifold.OrientationLift.ofHasGroupoid_modelOrientation,
    _root_.Orientation.signBasis_orientation, addHaar_planeBasis]
  simp only [Units.val_one, Int.cast_one, one_mul, RoughForm.signedInChartAt_one,
    extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ (chartAt (ℂ × ℂ) p).target
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

end Chart

section Product

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

attribute [local instance] isManifold_product

omit [IsManifold 𝓘(ℂ) ∞ B] in
private theorem contMDiff_real_fst :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (Prod.fst : B × B → B) :=
  contMDiff_real contMDiff_product_fst

omit [IsManifold 𝓘(ℂ) ∞ B] in
private theorem contMDiff_real_snd :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (Prod.snd : B × B → B) :=
  contMDiff_real contMDiff_product_snd

private theorem inChartAt_eq_mpullback {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ} (φ : RoughForm 𝓘(ℝ, E) M ℝ k) (p : M) (z : E)
    (v : Fin k → E) :
    φ.inChartAt p z v = mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm φ z v := by
  rw [← φ.mpullback_extChartAt_symm_eq_inChartAt p (by simp)]
  rfl

/-- A form pulled back from a factor in the product chart. -/
private theorem inChartAt_pullback {f : B × B → B} {g : ℂ × ℂ →L[ℝ] ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ f) (p : B)
    (hfg : f ∘ (chartAt (ℂ × ℂ) (p, p)).symm = (chartAt ℂ p).symm ∘ g)
    (σ : RoughForm 𝓘(ℝ, ℂ) B ℝ 2) {z : ℂ × ℂ} (hz : z ∈ (chartAt (ℂ × ℂ) (p, p)).target)
    (hg : g z ∈ (chartAt ℂ p).target) (u v : ℂ × ℂ) :
    mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (chartAt (ℂ × ℂ) (p, p)).symm
        (mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) f σ) z ![u, v] =
      σ.inChartAt p (g z) ![g u, g v] := by
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (chartAt (ℂ × ℂ) (p, p)).symm z :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) (x := ((p, p) : B × B))).contMDiffAt
      ((chartAt (ℂ × ℂ) ((p, p) : B × B)).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p).symm (g z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt ℂ p).open_target.mem_nhds hg)).mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) g z :=
    g.differentiableAt.mdifferentiableAt
  rw [← mpullback_comp_at h₁ (hf.mdifferentiable (by simp) _), hfg, mpullback_comp_at h₃ h₂,
    mpullback_apply, inChartAt_eq_mpullback]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [mfderiv_eq_fderiv, g.fderiv]
  fin_cases i <;> rfl

private theorem wedge_two_two {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (α β : RoughForm 𝓘(ℝ, E) M ℝ 2) (x : M) (a b c d : E) :
    α.wedge β x ![a, b, c, d] =
      α x ![a, b] * β x ![c, d] - α x ![a, c] * β x ![b, d] + α x ![a, d] * β x ![b, c] +
        α x ![b, c] * β x ![a, d] - α x ![b, d] * β x ![a, c] + α x ![c, d] * β x ![a, b] := by
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  exact ContinuousAlternatingMap.pairedWedge_mul_apply_two_two (α x) (β x) a b c d

/-- The product of the two pullbacks of a form in the product chart. -/
private theorem inChartAt_product (σ : RoughForm 𝓘(ℝ, ℂ) B ℝ 2) (p : B) {z : ℂ × ℂ}
    (hz : z ∈ (chartAt (ℂ × ℂ) ((p, p) : B × B)).target) :
    ((mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : B × B → B) σ).wedge
        (mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.snd : B × B → B) σ)).inChartAt (p, p) z planeBasis =
      σ.inChartAt p z.1 ![1, Complex.I] * σ.inChartAt p z.2 ![1, Complex.I] := by
  have hz' : z.1 ∈ (chartAt ℂ p).target ∧ z.2 ∈ (chartAt ℂ p).target := hz
  have h₁ := inChartAt_pullback (f := (Prod.fst : B × B → B)) (g := ContinuousLinearMap.fst ℝ ℂ ℂ)
    contMDiff_real_fst p rfl σ hz hz'.1
  have h₂ := inChartAt_pullback (f := (Prod.snd : B × B → B)) (g := ContinuousLinearMap.snd ℝ ℂ ℂ)
    contMDiff_real_snd p rfl σ hz hz'.2
  have h₀ (w : ℂ) (a : ℂ) : σ.inChartAt p w ![a, 0] = 0 :=
    (σ.inChartAt p w).map_coord_zero 1 rfl
  have h₀' (w : ℂ) (a : ℂ) : σ.inChartAt p w ![0, a] = 0 :=
    (σ.inChartAt p w).map_coord_zero 0 rfl
  rw [inChartAt_eq_mpullback, planeBasis_apply]
  refine (mpullback_apply _ _ z _).trans ?_
  have he (v₀ v₁ v₂ v₃ : ℂ × ℂ) (L : ℂ × ℂ → TangentSpace 𝓘(ℝ, ℂ × ℂ)
      ((chartAt (ℂ × ℂ) ((p, p) : B × B)).symm z)) :
      (fun i ↦ L (![v₀, v₁, v₂, v₃] i)) = ![L v₀, L v₁, L v₂, L v₃] := by
    funext i
    fin_cases i <;> rfl
  refine (congrArg _ (he _ _ _ _ _)).trans ((wedge_two_two _ _ _ _ _ _ _).trans ?_)
  have h₁' (u v : ℂ × ℂ) := (mpullback_apply_pair (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))
    (chartAt (ℂ × ℂ) ((p, p) : B × B)).symm
    (mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : B × B → B) σ) z u v).symm.trans (h₁ u v)
  have h₂' (u v : ℂ × ℂ) := (mpullback_apply_pair (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))
    (chartAt (ℂ × ℂ) ((p, p) : B × B)).symm
    (mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.snd : B × B → B) σ) z u v).symm.trans (h₂ u v)
  rw [h₁', h₁', h₁', h₁', h₁', h₁', h₂', h₂', h₂', h₂', h₂', h₂']
  simp [h₀, h₀']

variable [CompactSpace B]

/-- The product of the pullbacks of a form supported in a chart has the square of the integral. -/
private theorem integral_product (σ : SmoothForm 𝓘(ℝ, ℂ) B ℝ 2) (p : B)
    (hs : _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) σ.val ⊆ (chartAt ℂ p).source) :
    integralTopForm (surfaceOrientation (ℂ × ℂ) (B × B) finrank_complex_prod)
        ((mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : B × B → B) σ.val).wedge
          (mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.snd : B × B → B) σ.val)) =
      integralTopForm (realOrientation B) σ.val * integralTopForm (realOrientation B) σ.val := by
  let α := SmoothForm.mpullback (Prod.fst : B × B → B) contMDiff_real_fst σ
  let β := SmoothForm.mpullback (Prod.snd : B × B → B) contMDiff_real_snd σ
  have hw : IsSmoothForm 𝓘(ℝ, ℂ × ℂ) 0
      ((mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : B × B → B) σ.val).wedge
        (mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.snd : B × B → B) σ.val)) := by
    have h : IsSmoothForm 𝓘(ℝ, ℂ × ℂ) 0 (SmoothForm.wedge α β).val :=
      (SmoothForm.wedge α β).isSmoothForm.of_le (by simp)
    rwa [SmoothForm.coe_wedge, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback] at h
  have hsub : _root_.tsupport (α := (ℂ × ℂ) [⋀^Fin 4]→L[ℝ] ℝ)
      ((mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : B × B → B) σ.val).wedge
        (mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.snd : B × B → B) σ.val)) ⊆
      (chartAt (ℂ × ℂ) ((p, p) : B × B)).source := by
    have hcl := (_root_.isClosed_tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) σ.val)
    refine (closure_minimal (t := Prod.fst ⁻¹' _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) σ.val ∩
      Prod.snd ⁻¹' _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) σ.val) ?_
      ((hcl.preimage continuous_fst).inter (hcl.preimage continuous_snd))).trans
        fun x hx ↦ ⟨hs hx.1, hs hx.2⟩
    intro x hx
    have hz {γ δ : RoughForm 𝓘(ℝ, ℂ × ℂ) (B × B) ℝ 2} (h : γ x = 0 ∨ δ x = 0) :
        γ.wedge δ x = 0 := by
      ext v
      have hv : v = ![v 0, v 1, v 2, v 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hv]
      refine (wedge_two_two γ δ x _ _ _ _).trans ?_
      rcases h with h | h <;> simp [h]
    constructor
    · by_contra hn
      exact hx (hz (.inl (mpullback_apply_eq_zero
        (_root_.image_eq_zero_of_notMem_tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) hn))))
    · by_contra hn
      exact hx (hz (.inr (mpullback_apply_eq_zero
        (_root_.image_eq_zero_of_notMem_tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) hn))))
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  have hB := integralTopForm_reindex_complexManifoldOrientation_eq_integral
    (σ.isSmoothForm.of_le (by simp)) (isClosed_tsupport _).isCompact p hs
  rw [realOrientation, hB,
    integral_eq_integral_chart hw (isClosed_tsupport _).isCompact (p, p) hsub,
    ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ (chartAt (ℂ × ℂ) ((p, p) : B × B)).target
  · have hz' : z.1 ∈ (chartAt ℂ p).target ∧ z.2 ∈ (chartAt ℂ p).target := hz
    simp only [indicator_of_mem hz, indicator_of_mem hz'.1, indicator_of_mem hz'.2]
    exact inChartAt_product σ.val p hz
  · have hz' : ¬(z.1 ∈ (chartAt ℂ p).target ∧ z.2 ∈ (chartAt ℂ p).target) := hz
    simp only [indicator_of_notMem hz]
    by_cases h₁ : z.1 ∈ (chartAt ℂ p).target
    · rw [indicator_of_notMem (fun h ↦ hz' ⟨h₁, h⟩), mul_zero]
    · rw [indicator_of_notMem h₁, zero_mul]

variable [T2Space B] [ConnectedSpace B]

open LineCocycle CurveDivisor in
/-- A horizontal and a vertical fiber of a product of two curves meet once. -/
private theorem intersectionNumber_fibers (b : B) :
    ((line (point b)).pullback (contMDiff_product_fst (F := ℂ) (D := ℂ) (X := B) (B := B))
      ).intersectionNumber finrank_complex_prod
      ((line (point b)).pullback (contMDiff_product_snd (F := ℂ) (D := ℂ) (X := B) (B := B))) =
        1 := by
  have hi := contMDiff_product_incl (F := ℂ) (D := ℂ) (X := B) b
  have hp := contMDiff_product_snd (F := ℂ) (D := ℂ) (X := B) (B := B)
  have hs := isPointSection b
  have hd : IsDefiningSection ((line (point b)).pullbackSections hp
      (canonicalSection (point b) (point_nonneg b))) (range fun x : B ↦ (x, b)) := by
    have hz (x : B × B) : ((line (point b)).pullbackSections hp
        (canonicalSection (point b) (point_nonneg b))).val x = 0 ↔ x.2 = b := by
      change (canonicalSection (point b) (point_nonneg b)).val x.2 = 0 ↔ _
      refine ⟨fun h ↦ by_contra fun hn ↦ hs.away _ hn h, fun h ↦ ?_⟩
      rw [h]
      exact hs.at_point
    have hsurj (y : B) (hy : y = b) : Function.Surjective
        (sectionDifferential (canonicalSection (point b) (point_nonneg b)) y) := by
      subst hy
      have h₁ := (LineCocycle.vanishingOrder_one_iff_differential hs.at_point).mp hs.simple
      intro w
      refine ⟨(w / sectionDifferential (canonicalSection (point y) (point_nonneg y)) y 1) • (1 : ℂ),
        (ContinuousLinearMap.map_smul _ _ _).trans ?_⟩
      exact div_mul_cancel₀ w h₁
    refine ⟨fun x ↦ (hz x).trans ⟨fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩, ?_⟩, fun x hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      rfl
    · intro w
      obtain ⟨v, hv⟩ := hsurj x.2 ((hz x).mp hx) w
      obtain ⟨u, hu⟩ := surjective_mfderiv_product_snd (F := ℂ) (D := ℂ) x v
      exact ⟨u, (sectionDifferential_pullback hp _ x u).trans ((congrArg _ hu).trans hv)⟩
  rw [intersectionNumber_eq_degreeOnCurve finrank_complex_prod _ hi (isEmbedding_prodMkLeft b)
    (injective_mfderiv_product_incl b) hd, degreeOnCurve, pullback_comp]
  change ((line (point b)).pullback (contMDiff_id (I := 𝓘(ℂ)) (M := B))).degree = 1
  rw [LineCocycle.pullback_id, hs.degree_eq_one]

open CurveDivisor in
/-- A closed four-form on a product of curves with integral one and period one. -/
private theorem exists_form_integral_eq_one_period_eq_one :
    ∃ φ : closedForms 𝓘(ℝ, ℂ × ℂ) (B × B) 4,
      integralTopForm (surfaceOrientation (ℂ × ℂ) (B × B) finrank_complex_prod) φ.val.val = 1 ∧
        deRhamPeriodEquiv (ℂ × ℂ) (B × B) 4 (deRhamCohomology.mk 𝓘(ℝ, ℂ × ℂ) 4 φ)
          (surfaceFundamentalClass (B × B) finrank_complex_prod) = 1 := by
  let b : B := Classical.arbitrary B
  obtain ⟨τ, hτs, hτ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one
    (realOrientation B) b ((chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b))
  let τ' : closedForms 𝓘(ℝ, ℂ) B 2 :=
    ⟨τ.val, compactlySupportedClosedForms_le_closedForms 𝓘(ℝ, ℂ) 2 τ.property⟩
  have hper (u : IntegralHomology B 2) :
      deRhamPeriodEquiv ℂ B 2 (deRhamCohomology.mk 𝓘(ℝ, ℂ) 2 τ') u =
        ((line (point b)).chernPeriods u : ℝ) := by
    obtain ⟨r⟩ := nonempty_coordinateRadius b
    rw [ComplexGeometry.deRhamClass_eq_integral_smul (σ := τ') r.integral_pointForm]
    change (deRhamPeriodEquiv ℂ B 2 (integralTopForm (realOrientation B) τ.val.val • _)) u = _
    rw [hτ, one_smul]
    exact r.period_pointForm u
  have hpull {f : B × B → B} (hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f)
      (hf' : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ f) (u : IntegralHomology (B × B) 2) :
      deRhamPeriodEquiv (ℂ × ℂ) (B × B) 2
          (deRhamCohomology.mk 𝓘(ℝ, ℂ × ℂ) 2 (closedForms.mpullback f hf' 2 τ')) u =
        (((line (point b)).pullback hf).chernPeriods u : ℝ) := by
    rw [← deRhamCohomology.map_mk, deRhamPeriodEquiv_pullback hf' 2, hper]
    exact congrArg Int.cast ((line (point b)).eval_firstChern_pullback hf u).symm
  have h := period_product_eq_intersectionNumber finrank_complex_prod _ _ _ _
    (hpull contMDiff_product_fst contMDiff_real_fst)
    (hpull contMDiff_product_snd contMDiff_real_snd)
  rw [intersectionNumber_fibers, deRhamProduct_mk, Int.cast_one] at h
  refine ⟨_, ?_, h⟩
  have hint := integral_product τ.val b hτs
  rw [hτ, one_mul] at hint
  rw [SmoothForm.coe_wedge, closedForms.coe_mpullback, closedForms.coe_mpullback,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact hint

end Product

/-- **Integrals are periods on the fundamental class.** The period of a closed four-form on the
fundamental class of a compact connected complex surface is its integral. -/
theorem deRhamPeriod_surfaceFundamentalClass {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] (hE : finrank ℂ E = 2)
    (σ : closedForms 𝓘(ℝ, E) X 4) :
    deRhamPeriodEquiv E X 4 (realDeRhamClass E X 4 σ) (surfaceFundamentalClass X hE) =
      integralTopForm (surfaceOrientation E X hE) σ.val.val := by
  change deRhamPeriodEquiv E X 4 (deRhamCohomology.mk 𝓘(ℝ, E) 4 σ)
    (surfaceFundamentalClass X hE) = _
  obtain ⟨c, hc⟩ := SphereCollapse.exists_period_eq_mul_integral
  have h : ∀ (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
      [CompactSpace B] [ConnectedSpace B], c = 1 := by
    intro B _ _ _ _ _ _
    obtain ⟨φ, hφ, hφ'⟩ := exists_form_integral_eq_one_period_eq_one (B := B)
    have := isManifold_product (F := ℂ) (D := ℂ) (X := B) (B := B)
    have h := hc (ℂ × ℂ) (B × B) finrank_complex_prod φ
    rw [hφ, hφ', mul_one] at h
    exact h.symm
  rw [hc E X hE σ, h RiemannSphere, one_mul]

/-- **The intersection form is the integral of the exterior product.** On a compact connected
complex surface the topological intersection form on the classes of two closed two-forms is the
integral of their product. -/
theorem surfaceRealIntersectionForm_eq_integrated {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hE : finrank ℂ E = 2) (σ τ : closedForms 𝓘(ℝ, E) X 2) :
    surfaceRealIntersectionForm X hE
        (deRhamRestriction E 2 (realDeRhamClass E X 2 σ))
        (deRhamRestriction E 2 (realDeRhamClass E X 2 τ)) =
      integrated X hE σ.val τ.val := by
  rw [← deRhamIntersectionForm_eq_surfaceRealIntersectionForm]
  change deRhamPeriodEquiv E X 4 (deRhamProduct 𝓘(ℝ, E) X 2 2
    (deRhamCohomology.mk 𝓘(ℝ, E) 2 σ) (deRhamCohomology.mk 𝓘(ℝ, E) 2 τ)) _ = _
  rw [deRhamProduct_mk]
  refine (deRhamPeriod_surfaceFundamentalClass hE _).trans ?_
  rw [integrated_apply, SmoothForm.coe_wedge]

/-- On a connected surface the intersection form is the integral of the exterior product. -/
theorem deRhamIntersectionForm_realDeRhamClass {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hE : finrank ℂ E = 2) (σ τ : closedForms 𝓘(ℝ, E) X 2) :
    deRhamIntersectionForm X hE (realDeRhamClass E X 2 σ)
      (realDeRhamClass E X 2 τ) = integrated X hE σ.val τ.val := by
  rw [deRhamIntersectionForm_eq_surfaceRealIntersectionForm]
  exact surfaceRealIntersectionForm_eq_integrated hE σ τ

end ComplexGeometry
