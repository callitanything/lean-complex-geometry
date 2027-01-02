module

public import ComplexGeometryHRR.ChernWeil.VectorFrame
public import ComplexGeometryHRR.ChernWeil.Evaluation
public import ComplexGeometry.Curve.Orientation.PointPeriod
public import ComplexGeometry.Analysis.PuncturedSpace.Punctured
public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Curve.Euler.CurveSectionIndex
public import ComplexGeometry.Curve.Point.Fiber
public import ComplexGeometry.LineBundle.Chern.Operations
public import ComplexGeometry.Manifold.Covering.Basic
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamConnecting
public import ComplexGeometry.Manifold.Topology.RealEmbedding
public import ComplexGeometry.Manifold.Topology.SmoothRetraction
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import ComplexGeometry.Surface.Intersection.Euler.LocalProduct
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ProductCochain
public import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import ComplexGeometry.Topology.Homology.MayerVietoris.Evaluation
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import ComplexGeometry.Topology.Winding.Exponential

/-!
# Periods of the curvature of a line on a curve

Let a smooth family of lines on a curve be spanned by `s₀` near a point and by `s₁` on the
complement of the point, with `s₀ = z s₁` for a local coordinate `z`. The periods of
`(i/2π) tr (p F)` are then the negatives of the values of the first Chern class of the line of the
point.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular ComplexGeometry.CurveOrientation
open TopologicalSpace ResidueTrace
open scoped Manifold ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Pullback

variable {E M F N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

theorem pullback_vectorPotential (e : V) (s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (hs : ∀ x, s x ≠ 0)
    (f : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, E), M⟯) :
    SmoothForm.mpullback f f.contMDiff (vectorPotential e s hs) =
      vectorPotential e (s.comp f) fun x ↦ hs (f x) := by
  rw [vectorPotential, pullback_mapCoeff, frameConnection, pullback_castForm, pullback_mulForm,
    ← SmoothForm.mextDerivₗ_mpullback, pullback_ofFunction, pullback_ofFunction]
  rfl

theorem pullback_traceForm (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯) (h : ∀ x, g x * g x = g x)
    (f : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, E), M⟯) (k : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, End V), End V⟯)
    (hk : ∀ x, k x * k x = k x) (hf : ∀ x, g (f x) = k x) (n : ℕ) :
    SmoothForm.mpullback f f.contMDiff (complexTraceForm (endTrace V) (endTrace_mul_comm V)
      (isParallel_grassmann (mulForm_ofFunction h)) n).val =
        (complexTraceForm (endTrace V) (endTrace_mul_comm V)
          (isParallel_grassmann (mulForm_ofFunction hk)) n).val := by
  have hg : SmoothForm.mpullback f f.contMDiff (SmoothForm.ofFunction g) =
      SmoothForm.ofFunction k := by
    rw [pullback_ofFunction]
    congr 1
    ext1 x
    exact hf x
  refine (pullback_mapCoeff f.contMDiff _ _).trans (congrArg _ ?_)
  rw [pullback_curvaturePower, pullback_grassmann, hg]

end Pullback

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace B] [IsManifold 𝓘(ℝ, ℂ) ∞ B] {p : B} (c : CoordinateRadius p)

/-- The inclusion of an open subset. -/
def openInclusion (U : Opens B) : C^∞⟮𝓘(ℝ, ℂ), U; 𝓘(ℝ, ℂ), B⟯ := ⟨Subtype.val, contMDiff_subtypeVal⟩

/-- The inclusion of the punctured disc in the disc. -/
def discInclusion : C^∞⟮𝓘(ℝ, ℂ), c.punctured; 𝓘(ℝ, ℂ), coordinateDisc p c.radius⟯ :=
  ⟨Opens.inclusion inf_le_left, contMDiff_inclusion _⟩

/-- The inclusion of the punctured disc in the complement of the point. -/
def complementInclusion : C^∞⟮𝓘(ℝ, ℂ), c.punctured; 𝓘(ℝ, ℂ), pointComplement p⟯ :=
  ⟨Opens.inclusion inf_le_right, contMDiff_inclusion _⟩

variable (e : V) (he : ‖e‖ = 1)
  (g : C^∞⟮𝓘(ℝ, ℂ), B; 𝓘(ℝ, End V), End V⟯) (hg : ∀ x, g x * g x = g x)
  (s₀ : C^∞⟮𝓘(ℝ, ℂ), coordinateDisc p c.radius; 𝓘(ℝ, V), V⟯) (h₀ : ∀ x, s₀ x ≠ 0)
  (s₁ : C^∞⟮𝓘(ℝ, ℂ), pointComplement p; 𝓘(ℝ, V), V⟯) (h₁ : ∀ x, s₁ x ≠ 0)
  (hg₀ : ∀ x, g x.val = lineProjection (s₀ x)) (hg₁ : ∀ x, g x.val = lineProjection (s₁ x))
  (hs : ∀ x, s₀ (discInclusion c x) = c.coordinate x • s₁ (complementInclusion c x))

/-- The closed form `(i/2π) tr (p F)`, where `F` is the curvature of `2p dp - dp`. -/
def firstTraceForm : complexClosedForms ℂ B 2 :=
  (Complex.I / (2 * Real.pi)) • complexTraceForm (endTrace V) (endTrace_mul_comm V)
    (isParallel_grassmann (mulForm_ofFunction hg)) 1

/-- The linear map of coefficients that multiplies by `i/2π` and takes a part. -/
def scaledPart (L : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℝ :=
  L ∘L ((Complex.I / (2 * Real.pi)) • ContinuousLinearMap.id ℝ ℂ)

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] in
theorem coeff_firstTraceForm (L : ℂ →L[ℝ] ℝ) :
    (complexClosedCoeff L (firstTraceForm g hg)).val = SmoothForm.mapCoeff (scaledPart L)
      (complexTraceForm (endTrace V) (endTrace_mul_comm V)
        (isParallel_grassmann (mulForm_ofFunction hg)) 1).val := by
  apply Subtype.ext
  ext x v
  rw [complexClosedCoeff_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rfl

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] in
/-- A local primitive of a part of the form. -/
theorem primitive_part (he : ‖e‖ = 1) (L : ℂ →L[ℝ] ℝ) (U : Opens B)
    (s : C^∞⟮𝓘(ℝ, ℂ), U; 𝓘(ℝ, V), V⟯) (h : ∀ x, s x ≠ 0)
    (hgs : ∀ x : U, g x.val = lineProjection (s x)) :
    SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal
        (complexClosedCoeff L (firstTraceForm g hg)).val =
      mextDerivₗ 𝓘(ℝ, ℂ) 1 (SmoothForm.mapCoeff (scaledPart L) (vectorPotential e s h)) := by
  rw [coeff_firstTraceForm, pullback_mapCoeff, SmoothForm.mextDerivₗ_mapCoeff,
    ← trace_vectorProjection e s h he]
  exact congrArg _ (pullback_traceForm g hg (openInclusion U) (vectorProjection s h)
    (fun x ↦ lineProjection_mul_self (h x)) hgs 1)

include he h₀ h₁ hg₀ hg₁ hs in
theorem period_part (L : ℂ →L[ℝ] ℝ) (φ : closedForms 𝓘(ℝ, ℂ) c.punctured 1)
    (hφ : ∀ x (v : TangentSpace 𝓘(ℝ, ℂ) x), φ.val.val x ![v] =
      scaledPart L ((c.coordinate x)⁻¹ * mvfderiv 𝓘(ℝ, ℂ) c.coordinate x v))
    (u : IntegralHomology B 2) :
    have := c.sigmaCompact_punctured
    deRhamPeriodEquiv ℂ B 2 (deRhamCohomology.mk 𝓘(ℝ, ℂ) 2
        (complexClosedCoeff L (firstTraceForm g hg))) u =
      deRhamPeriodEquiv ℂ c.punctured 1 (deRhamCohomology.mk 𝓘(ℝ, ℂ) 1 φ)
        (homologyBoundary (coordinateDisc p c.radius).isOpen (pointComplement p).isOpen
          (coe_union_eq_univ_of_sup_eq_top (coordinateDisc_sup_pointComplement c.pos)) 1 u) := by
  have := c.sigmaCompact_punctured
  refine deRhamPeriodEquiv_of_primitives (coordinateDisc_sup_pointComplement c.pos) φ
    (SmoothForm.mapCoeff (scaledPart L) (vectorPotential e s₀ h₀))
    (SmoothForm.mapCoeff (scaledPart L) (vectorPotential e s₁ h₁)) ?_ _
    (primitive_part e g hg he L _ s₀ h₀ hg₀) (primitive_part e g hg he L _ s₁ h₁ hg₁) u
  have hf₀ : SmoothForm.mpullback (discInclusion c) (discInclusion c).contMDiff
      (vectorPotential e s₀ h₀) = vectorPotential e (s₀.comp (discInclusion c)) fun x ↦ h₀ _ :=
    pullback_vectorPotential e s₀ h₀ _
  have hf₁ : SmoothForm.mpullback (complementInclusion c) (complementInclusion c).contMDiff
      (vectorPotential e s₁ h₁) =
        vectorPotential e (s₁.comp (complementInclusion c)) fun x ↦ h₁ _ :=
    pullback_vectorPotential e s₁ h₁ _
  let f : C^∞⟮𝓘(ℝ, ℂ), c.punctured; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨c.coordinate, c.smooth_coordinate⟩
  have hd := vectorPotential_smul e (s₀.comp (discInclusion c)) (fun x ↦ h₀ _) he f
    c.coordinate_ne_zero (s₁.comp (complementInclusion c)) (fun x ↦ h₁ _) hs
  rw [pullback_mapCoeff, pullback_mapCoeff]
  refine (congrArg₂ (fun a b ↦ SmoothForm.mapCoeff (scaledPart L) a -
    SmoothForm.mapCoeff (scaledPart L) b) hf₀ hf₁).trans ?_
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by
    ext i
    fin_cases i
    rfl⟩
  rw [hφ, ← map_sub, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  refine congrArg (scaledPart L) ?_
  change (vectorPotential e (s₀.comp (discInclusion c)) _).val x ![w] -
    (vectorPotential e (s₁.comp (complementInclusion c)) _).val x ![w] = _
  rw [hd, add_sub_cancel_left]
  rfl

/-- The logarithm of the absolute value of the coordinate, divided by `2π`. -/
def logNorm : C^∞⟮𝓘(ℝ, ℂ), c.punctured; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ (4 * Real.pi)⁻¹ * Real.log (‖c.coordinate x‖ ^ 2), fun x ↦ by
    have h : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (4 * Real.pi)⁻¹ * Real.log (‖z‖ ^ 2)) (c.coordinate x) :=
      contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt.log
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (c.coordinate_ne_zero x))))
    exact h.contMDiffAt.comp x c.smooth_coordinate.contMDiffAt⟩

omit [CompactSpace B] [IsManifold 𝓘(ℝ, ℂ) ∞ B] in
theorem mvfderiv_logNorm (x : c.punctured) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ) (logNorm c) x v =
      scaledPart Complex.imCLM ((c.coordinate x)⁻¹ * mvfderiv 𝓘(ℝ, ℂ) c.coordinate x v) := by
  have hz := c.coordinate_ne_zero x
  have hn : ‖c.coordinate x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h₁ := (((hasStrictFDerivAt_norm_sq (c.coordinate x)).hasFDerivAt.log hn).const_mul
    (4 * Real.pi)⁻¹)
  have h₂ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.coordinate x :=
    c.smooth_coordinate.mdifferentiable (by simp) x
  have h := DFunLike.congr_fun (h₁.hasMFDerivAt.comp x h₂.hasMFDerivAt).mfderiv v
  refine h.trans ?_
  let z : ℂ := c.coordinate x
  let d : ℂ := mvfderiv 𝓘(ℝ, ℂ) c.coordinate x v
  change (4 * Real.pi)⁻¹ * ((‖z‖ ^ 2)⁻¹ * (2 • (inner ℝ z d))) =
    ((Complex.I / (2 * Real.pi)) * (z⁻¹ * d)).im
  have h₃ : Complex.I / (2 * Real.pi) * (z⁻¹ * d) =
      ((2 * Real.pi)⁻¹ : ℝ) * (Complex.I * (z⁻¹ * d)) := by
    push_cast
    ring
  rw [h₃, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.inv_def,
    Complex.normSq_eq_norm_sq, mul_right_comm, mul_comm _ (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ),
    Complex.re_ofReal_mul, Complex.inner, nsmul_eq_mul]
  push_cast
  ring

/-- The exact form of the imaginary part. -/
def exactPart : closedForms 𝓘(ℝ, ℂ) c.punctured 1 :=
  ⟨mextDerivₗ 𝓘(ℝ, ℂ) 0 (SmoothForm.ofFunction (logNorm c)),
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mpr (mextDeriv_mextDeriv _)⟩

omit [CompactSpace B] in
theorem mk_exactPart : deRhamCohomology.mk 𝓘(ℝ, ℂ) 1 (exactPart c) = 0 := by
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ]
  exact ⟨_, rfl⟩

omit [CompactSpace B] in
theorem puncturedForm_eq (x : c.punctured) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    -c.puncturedForm.val.val x ![v] =
      scaledPart Complex.reCLM ((c.coordinate x)⁻¹ * mvfderiv 𝓘(ℝ, ℂ) c.coordinate x v) := by
  have h₁ : c.logCovector.val x v = c.puncturedForm.val.val x ![v] := by
    have he := congrArg (fun q : closedForms 𝓘(ℝ,ℂ) c.punctured 1 ↦ q.val.val x ![v])
      ((closedOneFormEquiv ℂ c.punctured).apply_symm_apply c.puncturedForm)
    exact he
  rw [← h₁, c.logCovector_eq, windingForm_apply]
  let z : ℂ := c.coordinate x
  let d : ℂ := mvfderiv 𝓘(ℝ, ℂ) c.coordinate x v
  have hz : z ≠ 0 := c.coordinate_ne_zero x
  change -((ANNS.LineClass.period * z)⁻¹ * d).re = ((Complex.I / (2 * Real.pi)) * (z⁻¹ * d)).re
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : (Complex.I / (2 * Real.pi)) * (z⁻¹ * d) = -((ANNS.LineClass.period * z)⁻¹ * d) := by
    rw [ANNS.LineClass.period, mul_inv, mul_inv, Complex.inv_I]
    ring
  rw [h, Complex.neg_re]

include he h₀ h₁ hg₀ hg₁ hs in
/-- The periods are the negatives of the values of the Chern class of the line of the point. -/
theorem period_firstTraceForm (u : IntegralHomology B 2) :
    complexDeRhamPeriodEquiv ℂ B 2 (Submodule.Quotient.mk (firstTraceForm g hg)) u =
      -((CurveDivisor.line (CurveDivisor.point p)).chernPeriods u : ℂ) := by
  have := c.sigmaCompact_punctured
  have hr := period_part c e he g hg s₀ h₀ s₁ h₁ hg₀ hg₁ hs Complex.reCLM (-c.puncturedForm)
    (fun x v ↦ puncturedForm_eq c x v) u
  have hi := period_part c e he g hg s₀ h₀ s₁ h₁ hg₀ hg₁ hs Complex.imCLM (exactPart c)
    (fun x v ↦ by
      rw [← mvfderiv_logNorm]
      exact (mextDerivₗ_zero_apply _ x v).trans
        (by rw [SmoothForm.ofFunction_apply_zero])) u
  have hp := c.period_pointForm u
  rw [deRhamPeriodEquiv_of_primitives (coordinateDisc_sup_pointComplement c.pos) c.puncturedForm
    c.discForm c.complementForm c.difference c.pointForm c.exists_form.choose_spec.1
    c.exists_form.choose_spec.2] at hp
  rw [complexDeRhamPeriodEquiv_apply, complexDeRhamParts_mk, hr, hi, mk_exactPart, map_zero]
  have h2 : -c.puncturedForm = (-1 : ℝ) • c.puncturedForm :=
    Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦
      (neg_one_mul (c.puncturedForm.val.val x v)).symm))
  rw [h2, map_smul, map_smul, AddMonoidHom.smul_apply, smul_eq_mul, neg_one_mul]
  change ((-(deRhamPeriodEquiv ℂ c.punctured 1 _ _) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = _
  rw [hp]
  push_cast
  ring

end IndexInterop.ChernWeil
