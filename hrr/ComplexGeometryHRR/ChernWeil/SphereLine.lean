module

public import ComplexGeometryHRR.ChernWeil.LinePeriod
public import ComplexGeometryHRR.ChernWeil.CocycleTautological
public import ComplexGeometryHRR.LineConvention
public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.LineBundle.Picard.Chern
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# The first Chern class of a family of lines from its curvature

On the Riemann sphere the lines spanned by `e₀ + z e₁` form the bundle of degree `-1`. Both the
curvature form and the topological class are computed there, and this fixes the constant in the
comparison on every manifold.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular ComplexGeometry.CurveOrientation
open AtiyahSinger AtiyahSinger.ComplexBundle ComplexGeometry.RiemannSphere
open TopologicalSpace ResidueTrace
open scoped Manifold ContDiff InnerProductSpace TauCeti.ComplexManifold

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (e₀ e₁ : V) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫_ℂ = 0)

/-- The vector `e₀ + z e₁`. -/
def affineVector (x : RiemannSphere) : V := e₀ + affine x • e₁

/-- The vector `z⁻¹ e₀ + e₁`. -/
def infinityVector (x : RiemannSphere) : V := atInfinity x • e₀ + e₁

omit [FiniteDimensional ℂ V] in
theorem infinityVector_eq {x : RiemannSphere} (hx : x ≠ infinity) (h : x ∈ atInfinity.source) :
    infinityVector e₀ e₁ x = atInfinity x • affineVector e₀ e₁ x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z =>
    have hz : z ≠ 0 := by
      intro h0
      exact (mem_atInfinity_source _).mp h (congrArg _ h0)
    have ha : affine (z : RiemannSphere) = z := rfl
    rw [infinityVector, affineVector, atInfinity_coe, ha, smul_add, smul_smul,
      inv_mul_cancel₀ hz, one_smul]

include h₀ h₀₁ in
omit [FiniteDimensional ℂ V] in
theorem affineVector_ne_zero (x : RiemannSphere) : affineVector e₀ e₁ x ≠ 0 := by
  intro h
  have h' := congrArg (fun w ↦ ⟪e₀, w⟫_ℂ) h
  simp only [affineVector, inner_add_right, inner_smul_right, h₀₁, mul_zero, add_zero,
    inner_zero_right, inner_self_eq_norm_sq_to_K, h₀] at h'
  norm_num at h'

include h₁ h₀₁ in
omit [FiniteDimensional ℂ V] in
theorem infinityVector_ne_zero (x : RiemannSphere) : infinityVector e₀ e₁ x ≠ 0 := by
  intro h
  have h' := congrArg (fun w ↦ ⟪e₁, w⟫_ℂ) h
  have h₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := inner_eq_zero_symm.mp h₀₁
  simp only [infinityVector, inner_add_right, inner_smul_right, h₁₀, mul_zero, zero_add,
    inner_zero_right, inner_self_eq_norm_sq_to_K, h₁] at h'
  norm_num at h'

omit [FiniteDimensional ℂ V] in
theorem contDiff_complex_smul (w : V) : ContDiff ℝ ∞ fun z : ℂ ↦ z • w :=
  (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := V)).contDiff.comp
    (contDiff_id.prodMk contDiff_const)

theorem contMDiffOn_chart_real {φ : OpenPartialHomeomorph RiemannSphere ℂ}
    (h : φ ∈ atlas ℂ RiemannSphere) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas h)

omit [FiniteDimensional ℂ V] in
theorem contMDiffOn_affineVector :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (affineVector e₀ e₁) affine.source :=
  (contDiff_const.add (contDiff_complex_smul e₁)).contMDiff.comp_contMDiffOn
    (contMDiffOn_chart_real (chart_mem_atlas ℂ ((0 : ℂ) : RiemannSphere)))

omit [FiniteDimensional ℂ V] in
theorem contMDiffOn_infinityVector :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (infinityVector e₀ e₁) atInfinity.source :=
  ((contDiff_complex_smul e₀).add contDiff_const).contMDiff.comp_contMDiffOn
    (contMDiffOn_chart_real (chart_mem_atlas ℂ infinity))

open Classical in
/-- The vector that spans the line at each point. -/
def sphereVector (x : RiemannSphere) : V :=
  if x = infinity then infinityVector e₀ e₁ x else affineVector e₀ e₁ x

omit [FiniteDimensional ℂ V] in
theorem lineProjection_infinity {x : RiemannSphere} (hx : x ∈ atInfinity.source) :
    lineProjection (sphereVector e₀ e₁ x) = lineProjection (infinityVector e₀ e₁ x) := by
  rw [sphereVector]
  split_ifs with h
  · rfl
  · have hz : atInfinity x ≠ 0 := by
      intro h0
      refine h (atInfinity.injOn hx (by simp) ?_)
      rw [h0, atInfinity_infinity]
    rw [infinityVector_eq e₀ e₁ h hx, lineProjection_smul hz]

omit [FiniteDimensional ℂ V] in
theorem lineProjection_affine {x : RiemannSphere} (hx : x ≠ infinity) :
    lineProjection (sphereVector e₀ e₁ x) = lineProjection (affineVector e₀ e₁ x) := by
  rw [sphereVector, ite_eq_right hx]

/-- The projection onto the line at each point. -/
def sphereProjection : C^∞⟮𝓘(ℝ, ℂ), RiemannSphere; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun x ↦ lineProjection (sphereVector e₀ e₁ x), fun x ↦ by
    by_cases hx : x = infinity
    · subst hx
      have hs : infinity ∈ atInfinity.source := by simp
      have hc := ((contDiffAt_lineProjection
        (infinityVector_ne_zero e₀ e₁ h₁ h₀₁ infinity)).contMDiffAt).comp infinity
          ((contMDiffOn_infinityVector e₀ e₁ infinity hs).contMDiffAt
            (atInfinity.open_source.mem_nhds hs))
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [atInfinity.open_source.mem_nhds hs] with y hy
      exact lineProjection_infinity e₀ e₁ hy
    · have hs : x ∈ affine.source := hx
      have hc := ((contDiffAt_lineProjection
        (affineVector_ne_zero e₀ e₁ h₀ h₀₁ x)).contMDiffAt).comp x
          ((contMDiffOn_affineVector e₀ e₁ x hs).contMDiffAt (affine.open_source.mem_nhds hs))
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [affine.open_source.mem_nhds hs] with y hy
      exact lineProjection_affine e₀ e₁ hy⟩

omit [FiniteDimensional ℂ V] in
include h₀ h₁ h₀₁ in
theorem sphereVector_ne_zero (x : RiemannSphere) : sphereVector e₀ e₁ x ≠ 0 := by
  rw [sphereVector]
  split_ifs
  · exact infinityVector_ne_zero e₀ e₁ h₁ h₀₁ x
  · exact affineVector_ne_zero e₀ e₁ h₀ h₀₁ x

omit [FiniteDimensional ℂ V] in
theorem lineProjection_apply (s w : V) :
    lineProjection s w = ((((‖s‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪s, w⟫_ℂ) • s := by
  rw [lineProjection, real_smul_eq, mul_smul]
  rfl

omit [FiniteDimensional ℂ V] in
theorem range_lineProjection {s : V} (hs : s ≠ 0) :
    LinearMap.range (lineProjection s : End V).toLinearMap = Submodule.span ℂ {s} := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, (lineProjection_apply s w).symm⟩
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨s, ?_⟩
    refine (lineProjection_apply s s).trans ?_
    rw [inv_norm_sq_mul_inner hs, one_smul]

/-- The point of projective space of a vector. It is the point `HermitianProjectiveSpace.ofVector`,
but that definition normalizes the vector, and the formula of `lineProjection` is smooth in it. -/
def linePoint (s : V) (hs : s ≠ 0) : LineSpace V :=
  ⟨lineProjection s, lineProjection_mul_self hs, by
    rw [range_lineProjection hs]
    exact finrank_span_singleton hs, fun u w ↦ by
    change ⟪lineProjection s u, w⟫_ℂ = ⟪u, lineProjection s w⟫_ℂ
    rw [lineProjection_apply, lineProjection_apply, inner_smul_left, inner_smul_right, map_mul,
      Complex.conj_ofReal, inner_conj_symm]
    ring⟩

/-- The line at each point, as a point of projective space. -/
def sphereLine : C(RiemannSphere, LineSpace V) :=
  ⟨fun x ↦ linePoint (sphereVector e₀ e₁ x) (sphereVector_ne_zero e₀ e₁ h₀ h₁ h₀₁ x),
    (sphereProjection e₀ e₁ h₀ h₁ h₀₁).contMDiff.continuous.subtype_mk _⟩

/-- The divisor of the point at infinity. -/
local notation "D∞" => CurveDivisor.point (B := RiemannSphere) infinity

theorem equation_infinity (x : RiemannSphere) :
    CurveDivisor.equation D∞ infinity x = atInfinity x := by
  have h : D∞ infinity = 1 := by simp [CurveDivisor.point]
  rw [CurveDivisor.equation, h, zpow_one, curveParameter, chartAt_infinity, atInfinity_infinity,
    sub_zero]

theorem equation_affine {i : RiemannSphere} (hi : i ≠ infinity) (x : RiemannSphere) :
    CurveDivisor.equation D∞ i x = 1 := by
  have h : D∞ i = 0 := by
    simp [CurveDivisor.point, Function.locallyFinsuppWithin.single_apply, hi]
  rw [CurveDivisor.equation, h, zpow_zero]

theorem ne_infinity_of_mem {i x : RiemannSphere} (hi : i ≠ infinity)
    (hx : x ∈ CurveDivisor.domain D∞ i) : x ≠ infinity := by
  rintro rfl
  have h := CurveDivisor.eq_zero_of_mem_domain D∞ hx hi.symm
  simp [CurveDivisor.point] at h

/-- The dual of the line of the point at infinity. -/
def sphereCocycle : LineCocycle ℂ RiemannSphere RiemannSphere := (CurveDivisor.line D∞).power (-1)

theorem indexChern_sphereCocycle : indexChern sphereCocycle =
    singularCohomologyPullback ℤ (sphereLine e₀ e₁ h₀ h₁ h₀₁) 2
      (HermitianProjectiveSpace.tautologicalChernRoot V) := by
  classical
  have hr (x : RiemannSphere) : LinearMap.range ((sphereLine e₀ e₁ h₀ h₁ h₀₁) x).val.toLinearMap =
      Submodule.span ℂ {sphereVector e₀ e₁ x} :=
    range_lineProjection (sphereVector_ne_zero e₀ e₁ h₀ h₁ h₀₁ x)
  have hsrc {x : RiemannSphere} (hx : x ∈ CurveDivisor.domain D∞ infinity) :
      x ∈ atInfinity.source := hx.1
  have hsp {s t : V} (hs : s ≠ 0) (ht : t ≠ 0) (h : lineProjection s = lineProjection t) :
      t ∈ Submodule.span ℂ {s} := by
    rw [← range_lineProjection hs, h, range_lineProjection ht]
    exact Submodule.mem_span_singleton_self t
  refine indexChern_eq_pullback sphereCocycle _
    (fun i ↦ if i = infinity then infinityVector e₀ e₁ else affineVector e₀ e₁)
      (fun i ↦ ?_) (fun i x hx ↦ ?_) (fun i x hx ↦ ?_) (fun i j x hi hj ↦ ?_)
  · by_cases hi : i = infinity
    · subst hi
      simp only [ite_true]
      exact (contMDiffOn_infinityVector e₀ e₁).continuousOn.mono fun x hx ↦ hsrc hx
    · simp only [hi, ite_false]
      exact (contMDiffOn_affineVector e₀ e₁).continuousOn.mono fun x hx ↦ ne_infinity_of_mem hi hx
  · split_ifs
    · exact infinityVector_ne_zero e₀ e₁ h₁ h₀₁ x
    · exact affineVector_ne_zero e₀ e₁ h₀ h₀₁ x
  · rw [hr]
    by_cases hi : i = infinity
    · subst hi
      simp only [ite_true]
      exact hsp (sphereVector_ne_zero e₀ e₁ h₀ h₁ h₀₁ x) (infinityVector_ne_zero e₀ e₁ h₁ h₀₁ x)
        (lineProjection_infinity e₀ e₁ (hsrc hx))
    · simp only [hi, ite_false]
      exact hsp (sphereVector_ne_zero e₀ e₁ h₀ h₁ h₀₁ x) (affineVector_ne_zero e₀ e₁ h₀ h₀₁ x)
        (lineProjection_affine e₀ e₁ (ne_infinity_of_mem hi hx))
  · change _ = (CurveDivisor.factor D∞ i j x) ^ (-1 : ℤ) • _
    rw [zpow_neg_one, CurveDivisor.factor]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right hij]
      by_cases h : i = infinity
      · subst h
        have hj' : j ≠ infinity := fun h ↦ hij h.symm
        have hx := ne_infinity_of_mem hj' hj
        simp only [hj', ite_true, ite_false]
        rw [equation_infinity, equation_affine hj', one_div, inv_inv,
          infinityVector_eq e₀ e₁ hx (hsrc hi)]
      · by_cases hj' : j = infinity
        · subst hj'
          have hx := ne_infinity_of_mem h hi
          have hz : atInfinity x ≠ 0 := by
            intro h0
            exact hx (atInfinity.injOn (hsrc hj) (by simp) (h0.trans atInfinity_infinity.symm))
          simp only [h, ite_true, ite_false]
          rw [equation_infinity, equation_affine h, div_one, infinityVector_eq e₀ e₁ hx (hsrc hj),
            smul_smul, inv_mul_cancel₀ hz, one_smul]
        · simp only [h, hj', ite_false]
          rw [equation_affine h, equation_affine hj']
          simp

/-- The class of the tautological lines on the sphere is the negative of the class of a point. -/
theorem integralValue_sphereLine (u : IntegralHomology RiemannSphere 2) :
    integralValue (singularCohomologyPullback ℤ (sphereLine e₀ e₁ h₀ h₁ h₀₁) 2
        (HermitianProjectiveSpace.tautologicalChernRoot V)) u =
      -(CurveDivisor.line D∞).chernPeriods u := by
  have : SecondCountableTopology RiemannSphere := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  rw [← indexChern_sphereCocycle, index_chern_lift]
  refine (sphereCocycle.kronecker_firstChernLift u).trans ?_
  rw [sphereCocycle, LineCocycle.firstChern_power, neg_one_zsmul, map_neg]
  rfl

/-- The periods of the curvature form on the sphere. -/
theorem period_sphereProjection (u : IntegralHomology RiemannSphere 2) :
    complexDeRhamPeriodEquiv ℂ RiemannSphere 2 (Submodule.Quotient.mk
        (firstTraceForm (sphereProjection e₀ e₁ h₀ h₁ h₀₁) fun x ↦
          lineProjection_mul_self (sphereVector_ne_zero e₀ e₁ h₀ h₁ h₀₁ x))) u =
      -((CurveDivisor.line D∞).chernPeriods u : ℂ) := by
  obtain ⟨c⟩ := nonempty_coordinateRadius infinity
  have hd (x : coordinateDisc infinity c.radius) : x.val ∈ atInfinity.source := x.property.1
  let s₀ : C^∞⟮𝓘(ℝ, ℂ), coordinateDisc infinity c.radius; 𝓘(ℝ, V), V⟯ :=
    ⟨fun x ↦ infinityVector e₀ e₁ x.val,
      (contMDiffOn_infinityVector e₀ e₁).comp_contMDiff contMDiff_subtypeVal hd⟩
  let s₁ : C^∞⟮𝓘(ℝ, ℂ), pointComplement infinity; 𝓘(ℝ, V), V⟯ :=
    ⟨fun x ↦ affineVector e₀ e₁ x.val,
      (contMDiffOn_affineVector e₀ e₁).comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩
  refine period_firstTraceForm c e₀ h₀ _ _ s₀
    (fun x ↦ infinityVector_ne_zero e₀ e₁ h₁ h₀₁ x.val) s₁
    (fun x ↦ affineVector_ne_zero e₀ e₁ h₀ h₀₁ x.val)
    (fun x ↦ lineProjection_infinity e₀ e₁ (hd x))
    (fun x ↦ lineProjection_affine e₀ e₁ x.property) (fun x ↦ ?_) u
  have hc : c.coordinate x = atInfinity x.val := by
    change curveParameter infinity x.val = _
    rw [curveParameter, chartAt_infinity, atInfinity_infinity, sub_zero]
  rw [hc]
  exact infinityVector_eq e₀ e₁ x.property.2 x.property.1.1

/-- The constant in the comparison is one. -/
theorem comparison_constant (hV : 2 ≤ Module.finrank ℂ V) {z : ℂ}
    (hz : ∀ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      [SigmaCompactSpace M] (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯)
      (h : ∀ x, g x * g x = g x) (q : C(M, LineSpace V)) (_ : ∀ x, (q x).val = g x),
      firstTraceClass g h = z • singularCohomologyPullback ℂ q 2
        (complexClass (HermitianProjectiveSpace.tautologicalChernRoot V))) : z = 1 := by
  let b := (stdOrthonormalBasis ℂ V)
  let i₀ : Fin (Module.finrank ℂ V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ V) := ⟨1, by omega⟩
  have h₀ : ‖b i₀‖ = 1 := b.norm_eq_one i₀
  have h₁ : ‖b i₁‖ = 1 := b.norm_eq_one i₁
  have h₀₁ : ⟪b i₀, b i₁⟫_ℂ = 0 := b.inner_eq_zero (by simp [i₀, i₁])
  obtain ⟨y, hy⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (chains RiemannSphere) 2
    (curveFundamentalClass RiemannSphere)
  have hs := hz (sphereProjection (b i₀) (b i₁) h₀ h₁ h₀₁) (fun x ↦
    lineProjection_mul_self (sphereVector_ne_zero (b i₀) (b i₁) h₀ h₁ h₀₁ x))
    (sphereLine (b i₀) (b i₁) h₀ h₁ h₀₁) fun _ ↦ rfl
  have hv := congrArg (cycleValue y) hs
  rw [map_smul, ← complexClass_pullback, cycleValue_complexClass, integralValue_sphereLine] at hv
  have hp := (cycleValue_deRhamSingular y (Submodule.Quotient.mk (firstTraceForm
    (sphereProjection (b i₀) (b i₁) h₀ h₁ h₀₁) fun x ↦ lineProjection_mul_self
      (sphereVector_ne_zero (b i₀) (b i₁) h₀ h₁ h₀₁ x)))).trans
        (period_sphereProjection (b i₀) (b i₁) h₀ h₁ h₀₁ (cycleClass y))
  have hv' := hp.symm.trans hv
  have hd : (CurveDivisor.line D∞).chernPeriods (cycleClass y) = 1 := by
    have hc : cycleClass y = curveFundamentalClass RiemannSphere := hy
    rw [hc, LineCocycle.chernPeriods_curveFundamentalClass]
    exact degree_hyperplane
  rw [hd] at hv'
  simpa using hv'.symm

/-- **The class of `(i/2π) tr (p F)` for a smooth family of lines is the first Chern class.** The
family is a map `q` to projective space whose projections `p` form a smooth function, and `F` is the
curvature of `2p dp - dp`. The first Chern class is that of the tautological line, pulled back along
`q`. The hypothesis on `V` comes from the comparison on projective space. -/
theorem firstTraceClass_eq (hV : 2 ≤ Module.finrank ℂ V) {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯) (h : ∀ x, g x * g x = g x) (q : C(M, LineSpace V))
    (hq : ∀ x, (q x).val = g x) : firstTraceClass g h =
      complexClass (singularCohomologyPullback ℤ q 2
        (HermitianProjectiveSpace.tautologicalChernRoot V)) := by
  obtain ⟨z, -, hz⟩ := exists_firstTraceClass_eq V hV
  rw [hz g h q hq, comparison_constant hV hz, one_smul, complexClass_pullback]

/-- The universal class of the curvature form restricts to the first Chern class of the tautological
line. -/
theorem universal_firstTraceClass (hV : 2 ≤ Module.finrank ℂ V) :
    singularCohomologyPullback ℂ (projectiveInclusion V) 2
      (firstTraceClass (nearRetraction V) (nearRetraction_idempotent V)) =
        complexClass (HermitianProjectiveSpace.tautologicalChernRoot V) := by
  obtain ⟨z, hz, h⟩ := exists_firstTraceClass_eq V hV
  rw [hz, comparison_constant hV h, one_smul]

end IndexInterop.ChernWeil
