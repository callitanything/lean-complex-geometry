module

import ComplexGeometry.Surface.Intersection.HodgeIndex.Pointwise
import ComplexGeometry.Surface.Orientation.ProductPeriod
public import ComplexGeometry.Manifold.Hermitian.RealHodge
public import ComplexGeometry.Manifold.Hermitian.HardLefschetz
public import ComplexGeometry.Surface.Intersection.Pairing.DeRham
import ComplexGeometry.Manifold.OneForm.Cohomology.TopIntegral
import ComplexGeometry.Surface.Period.Pointwise.Orientation
import ComplexGeometry.Surface.Period.Pointwise.Vanishing

/-!
# The intersection form on real classes of type `(1, 1)`

On a compact connected Kähler surface the intersection form is positive on the Kähler class and
negative definite on the real classes of type `(1, 1)` which are orthogonal to it.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open TauCeti Module Singular FormComparison SurfaceAnalysis.Pointwise
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  (hE : finrank ℂ E = 2)

/-- A de Rham class of degree four on a connected surface is determined by its value on the
fundamental class. -/
theorem fundamentalPeriod_injective [ConnectedSpace X] :
    Function.Injective (fundamentalPeriod (X := X) hE) := by
  refine (injective_iff_map_eq_zero (fundamentalPeriod (X := X) hE)).mpr fun a ha ↦ ?_
  obtain ⟨σ, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, E) 4 a
  exact topClass_eq_zero_of_integral_eq_zero (surfaceOrientation E X hE) σ
    ((deRhamPeriod_surfaceFundamentalClass hE σ).symm.trans ha)

private theorem intersectionForm_mk [ConnectedSpace X]
    (σ τ : closedForms 𝓘(ℝ, E) X 2) :
    deRhamIntersectionForm X hE (deRhamCohomology.mk 𝓘(ℝ, E) 2 σ)
      (deRhamCohomology.mk 𝓘(ℝ, E) 2 τ) = integrated X hE σ.val τ.val := by
  change deRhamIntersectionForm X hE (realDeRhamClass E X 2 σ)
    (realDeRhamClass E X 2 τ) = _
  exact deRhamIntersectionForm_realDeRhamClass hE σ τ

namespace HermitianMetric

variable {g : HermitianMetric E X} (hg : g.IsKahler)

/-- The Kähler class as a real de Rham class. -/
@[expose] def IsKahler.realClass : deRhamCohomology 𝓘(ℝ, E) X 2 :=
  deRhamCohomology.mk 𝓘(ℝ, E) 2
    ⟨g.fundamentalForm, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mpr hg⟩

omit [T2Space X] [CompactSpace X] in
/-- The complexification of the real Kähler class is the Kähler class. -/
theorem IsKahler.complexify_realClass : complexify E X 2 hg.realClass = hg.kahlerClass :=
  complexify_mk _ hg.closedForm rfl

omit [T2Space X] [CompactSpace X] in
private theorem invariant_fundamentalForm (x : X) : Invariant (E := E) (g.fundamentalForm.val x) :=
  fun u v ↦ (g.fundamentalForm_apply x _ _).trans
    ((g.inner_I x _ _).trans (g.fundamentalForm_apply x u v).symm)

omit [T2Space X] [CompactSpace X] in
include hg in
/-- The Kähler class has type `(1, 1)`. -/
theorem realClass_mem_realHodgePiece : hg.realClass ∈ realHodgePiece E X 2 1 := by
  rw [mem_realHodgePiece, hg.complexify_realClass]
  exact kahlerClass_mem_hodgePiece hg

/-- The Kähler class has positive square. -/
theorem intersectionForm_realClass_pos [ConnectedSpace X] :
    0 < deRhamIntersectionForm X hE hg.realClass hg.realClass := by
  rw [IsKahler.realClass, intersectionForm_mk, integrated_square]
  have hs : IsSmoothForm 𝓘(ℝ, E) 0 (surfaceSquare E g.fundamentalForm.val) := by
    rw [square_wedge, ← SmoothForm.coe_wedge]
    exact (SmoothForm.wedge g.fundamentalForm g.fundamentalForm).isSmoothForm.of_le (by simp)
  have hp (x : X) (c : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
      (hc : c.orientation = (surfaceOrientation E X hE).orientationAt x) :
      0 < surfaceSquare E g.fundamentalForm.val x c :=
    (g.invariant_fundamentalForm x).square_pos (E := E) hE
      (fun v hv ↦ g.fundamentalForm_pos x hv) c (hc.trans (orientation_at hE x))
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  let b := Module.finBasisOfFinrankEq ℂ E hE
  have hb : (realBasis b).orientation = (surfaceOrientation E X hE).orientationAt x :=
    (realBasis_orientation b hE).trans (orientation_at hE x).symm
  exact integralTopForm_pos _ hs (isClosed_tsupport _).isCompact (fun x c hc ↦ (hp x c hc).le)
    ⟨x, (realBasis b : Basis (Fin 4) ℝ E), hb, hp x _ hb⟩

/-- **The negative part of the index theorem.** On a connected surface a nonzero
real class of type `(1, 1)` orthogonal to the Kähler class has negative square. -/
theorem intersectionForm_neg [ConnectedSpace X] {a : deRhamCohomology 𝓘(ℝ, E) X 2}
    (ha : a ∈ realHodgePiece E X 2 1) (ho : deRhamIntersectionForm X hE a hg.realClass = 0)
    (hne : a ≠ 0) : deRhamIntersectionForm X hE a a < 0 := by
  obtain ⟨φ, hφ, hφa⟩ := (mem_hodgePiece (by norm_num)).mp (mem_realHodgePiece.mp ha)
  obtain ⟨η, hη, ht, hx⟩ := exists_harmonic_representative hg hφ φ.property
  let η' : complexClosedForms E X 2 := ⟨η, g.harmonic_le_closed hη⟩
  have hηa : deRhamClass E X 2 η' = complexify E X 2 a :=
    (deRhamClass_eq_iff.mpr hx).symm.trans hφa
  let β := complexClosedCoeff Complex.reCLM η'
  have hβa : deRhamCohomology.mk 𝓘(ℝ, E) 2 β = a := by
    have h := congrArg (fun c ↦ (complexDeRhamParts E X 2 c).1) hηa
    rw [complexDeRhamParts_complexify] at h
    exact h
  have hp : deRhamProduct 𝓘(ℝ, E) X 2 2 a hg.realClass = 0 :=
    fundamentalPeriod_injective hE (ho.trans (LinearMap.map_zero _).symm)
  have hL : g.lefschetz η = 0 := by
    have h := harmonicEquiv_lefschetz hg ⟨η, hη⟩
    have h₀ : classLefschetz hg.kahlerClass 2 (harmonicEquiv hg 2 ⟨η, hη⟩) = 0 := by
      refine (congrArg (classLefschetz hg.kahlerClass 2) hηa).trans ?_
      rw [classLefschetz_apply, ← hg.complexify_realClass, complexify_product, hp,
        LinearMap.map_zero]
    exact congrArg Subtype.val ((harmonicEquiv hg 4).map_eq_zero_iff.mp (h.trans h₀))
  have hw : SmoothForm.wedge β.val g.fundamentalForm = 0 := by
    have h := congrArg (SmoothForm.mapCoeff Complex.reCLM)
      ((g.lefschetz_eq_wedge η).symm.trans hL)
    have h₁ : SmoothForm.mapCoeff Complex.reCLM g.complexFundamentalForm = g.fundamentalForm :=
      Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
        simp [HermitianMetric.complexFundamentalForm])
    have h₂ : SmoothForm.mapCoeff Complex.imCLM g.complexFundamentalForm = 0 :=
      Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
        simp [HermitianMetric.complexFundamentalForm])
    rw [LinearMap.map_zero] at h
    have h₃ := (re_wedgeWith_mul η g.complexFundamentalForm).symm.trans h
    rw [h₁, h₂, LinearMap.map_zero, sub_zero] at h₃
    exact h₃
  have hi (x : X) : Invariant (E := E) (β.val.val x) := fun u v ↦ by
    refine (complexClosedCoeff_apply Complex.reCLM η' x _).trans ?_
    refine (congrArg Complex.re (apply_smul_I_of_isOfType ht x u v)).trans ?_
    exact (complexClosedCoeff_apply Complex.reCLM η' x _).symm
  have hwx (x : X) : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (β.val.val x) (g.fundamentalForm.val x) = 0 := by
    have h := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) X ℝ 4 ↦ φ.val x) hw
    change (SmoothForm.wedge β.val g.fundamentalForm).val x = 0 at h
    rwa [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply'] at h
  choose f hf hf₀ using fun x ↦ (hi x).exists_trace_eq_zero (g.invariant_fundamentalForm x) hE
    (fun v hv ↦ g.fundamentalForm_pos x hv) (hwx x)
  have hs : IsSmoothForm 𝓘(ℝ, E) 0 (surfaceSquare E β.val.val) := by
    rw [square_wedge, ← SmoothForm.coe_wedge]
    exact (SmoothForm.wedge β.val β.val).isSmoothForm.of_le (by simp)
  have hβ₀ : β.val.val ≠ 0 := fun h ↦ hne (by
    rw [← hβa, show β = 0 from Subtype.ext (Subtype.ext h), LinearMap.map_zero])
  rw [← hβa, intersectionForm_mk, integrated_square]
  exact trace_integral hE β.val.val hi hs (fun i x ↦ f x i) hf hf₀ hβ₀

end HermitianMetric

end ComplexGeometry
