module

public import ComplexGeometryHRR.ChernWeil.Idempotent
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ClassProduct

/-!
# Trace classes of idempotents

An idempotent function with values in an algebra defines closed trace forms of all even degrees.
Their classes can be computed with every connection for which the idempotent is parallel, are
natural in the manifold and are additive on orthogonal families.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular
open scoped Manifold ContDiff

section Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
  (τ : B →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))

/-- The real class of the trace form of degree `2k` of an idempotent. -/
def realTraceClass {p : SmoothForm I M B 0} (hp : mulForm p p = p) (k : ℕ) :
    deRhamCohomology I M (2 * k) :=
  deRhamCohomology.mk I (2 * k) (traceForm τ hτ (isParallel_grassmann hp) k)

/-- Every connection for which the idempotent is parallel computes the class. -/
theorem mk_traceForm {p : SmoothForm I M B 0} (hp : mulForm p p = p) {A : SmoothForm I M B 1}
    (h : IsParallel A A p) (k : ℕ) :
    deRhamCohomology.mk I (2 * k) (traceForm τ hτ h k) = realTraceClass τ hτ hp k :=
  mk_traceForm_eq τ hτ h _ k

/-- A linear map of the coefficients commutes with pullback. -/
theorem pullback_mapCoeff {E' H' N F G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : N → M} (hf : ContMDiff J I ∞ f) (L : F →L[ℝ] G) {k : ℕ}
    (θ : SmoothForm I M F k) : SmoothForm.mpullback f hf (SmoothForm.mapCoeff L θ) =
      SmoothForm.mapCoeff L (SmoothForm.mpullback f hf θ) := by
  apply Subtype.ext
  ext x v
  simp

/-- The pullback of an idempotent is an idempotent. -/
theorem pullback_idempotent {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {f : N → M} (hf : ContMDiff J I ∞ f) {p : SmoothForm I M B 0}
    (hp : mulForm p p = p) : mulForm (SmoothForm.mpullback f hf p) (SmoothForm.mpullback f hf p) =
      SmoothForm.mpullback f hf p :=
  (pullback_mulForm hf p p).symm.trans (congrArg _ hp)

/-- The class is natural for smooth maps. -/
theorem map_realTraceClass {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {f : N → M} (hf : ContMDiff J I ∞ f) {p : SmoothForm I M B 0}
    (hp : mulForm p p = p) (k : ℕ) :
    deRhamCohomology.map f hf (2 * k) (realTraceClass τ hτ hp k) =
      realTraceClass τ hτ (pullback_idempotent hf hp) k := by
  rw [realTraceClass, deRhamCohomology.map_mk]
  refine congrArg _ (Subtype.ext ((closedForms.coe_mpullback _ _ _ _).trans
    ((pullback_mapCoeff hf τ _).trans (congrArg _ ?_))))
  rw [pullback_curvaturePower, pullback_grassmann]

/-- The class of a sum of orthogonal idempotents. -/
theorem realTraceClass_sum {ι : Type*} [Fintype ι] {p : ι → SmoothForm I M B 0}
    (hp : ∀ i, mulForm (p i) (p i) = p i) (ho : ∀ i j, i ≠ j → mulForm (p i) (p j) = 0)
    (h1 : ∀ x, ∑ i, (p i).val x 0 = 1) (s : Finset ι)
    (hs : mulForm (∑ i ∈ s, p i) (∑ i ∈ s, p i) = ∑ i ∈ s, p i) (k : ℕ) :
    realTraceClass τ hτ hs k = ∑ i ∈ s, realTraceClass τ hτ (hp i) k := by
  have hA (i : ι) := isParallel_family hp ho h1 i
  have hsA : IsParallel (familyConnection p) (familyConnection p) (∑ i ∈ s, p i) := by
    rw [IsParallel, map_sum, map_sum, map_sum, LinearMap.sum_apply, map_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hA i
  rw [← mk_traceForm τ hτ hs hsA k, Finset.sum_congr rfl fun i _ ↦
    (mk_traceForm τ hτ (hp i) (hA i) k).symm, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  refine ((congrArg _ (curvaturePower_sum s _ p k)).trans (map_sum _ _ _)).trans ?_
  exact (map_sum (closedForms I M (2 * k)).subtype (fun i ↦ traceForm τ hτ (hA i) k) s).symm

end Real

section Complex

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
  (T : B →L[ℂ] ℂ) (hT : ∀ a b, T (a * b) = T (b * a))

local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B

/-- The real part of a complex trace. -/
def reTrace : B →L[ℝ] ℝ := Complex.reCLM ∘L T.restrictScalars ℝ

/-- The imaginary part of a complex trace. -/
def imTrace : B →L[ℝ] ℝ := Complex.imCLM ∘L T.restrictScalars ℝ

include hT in
theorem reTrace_mul_comm (a b : B) : reTrace T (a * b) = reTrace T (b * a) :=
  congrArg Complex.re (hT a b)

include hT in
theorem imTrace_mul_comm (a b : B) : imTrace T (a * b) = imTrace T (b * a) :=
  congrArg Complex.im (hT a b)

/-- The closed complex trace form of a connection. -/
def complexTraceForm {A : SmoothForm 𝓘(ℝ, E) M B 1} {p : SmoothForm 𝓘(ℝ, E) M B 0}
    (h : IsParallel A A p) (k : ℕ) : complexClosedForms E M (2 * k) :=
  ⟨SmoothForm.mapCoeff (T.restrictScalars ℝ) (curvaturePower A p k),
    mextDeriv_trace_eq_zero (T.restrictScalars ℝ) hT (even_two_mul k)
      (isParallel_curvaturePower h k)⟩

/-- The complex class of the trace form of degree `2k` of an idempotent. -/
def traceClass {p : SmoothForm 𝓘(ℝ, E) M B 0} (hp : mulForm p p = p) (k : ℕ) :
    ComplexDeRham E M (2 * k) :=
  Submodule.Quotient.mk (complexTraceForm T hT (isParallel_grassmann hp) k)

theorem complexTraceForm_apply {A : SmoothForm 𝓘(ℝ, E) M B 1} {p : SmoothForm 𝓘(ℝ, E) M B 0}
    (h : IsParallel A A p) (k : ℕ) (x : M) (v : Fin (2 * k) → TangentSpace 𝓘(ℝ, E) x) :
    (complexTraceForm T hT h k).val.val x v = T ((curvaturePower A p k).val x v) := by
  rw [complexTraceForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rfl

theorem traceForm_apply (τ : B →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {A : SmoothForm 𝓘(ℝ, E) M B 1} {p : SmoothForm 𝓘(ℝ, E) M B 0} (h : IsParallel A A p) (k : ℕ)
    (x : M) (v : Fin (2 * k) → TangentSpace 𝓘(ℝ, E) x) :
    (traceForm τ hτ h k).val.val x v = τ ((curvaturePower A p k).val x v) := by
  rw [traceForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

/-- The real and imaginary parts are the classes for the two parts of the trace. -/
theorem parts_mk_complexTraceForm {A : SmoothForm 𝓘(ℝ, E) M B 1} {p : SmoothForm 𝓘(ℝ, E) M B 0}
    (h : IsParallel A A p) (k : ℕ) :
    complexDeRhamParts E M (2 * k) (Submodule.Quotient.mk (complexTraceForm T hT h k)) =
      (deRhamCohomology.mk 𝓘(ℝ, E) (2 * k) (traceForm (reTrace T)
          (reTrace_mul_comm T hT) h k),
        deRhamCohomology.mk 𝓘(ℝ, E) (2 * k) (traceForm (imTrace T)
          (imTrace_mul_comm T hT) h k)) := by
  rw [complexDeRhamParts_mk]
  refine Prod.ext ?_ ?_
  · refine congrArg (deRhamCohomology.mk 𝓘(ℝ, E) (2 * k)) (Subtype.ext (Subtype.ext ?_))
    ext x v
    rw [complexClosedCoeff_apply, complexTraceForm_apply, traceForm_apply]
    rfl
  · refine congrArg (deRhamCohomology.mk 𝓘(ℝ, E) (2 * k)) (Subtype.ext (Subtype.ext ?_))
    ext x v
    rw [complexClosedCoeff_apply, complexTraceForm_apply, traceForm_apply]
    rfl

/-- Every connection for which the idempotent is parallel computes the complex class. -/
theorem mk_complexTraceForm {p : SmoothForm 𝓘(ℝ, E) M B 0} (hp : mulForm p p = p)
    {A : SmoothForm 𝓘(ℝ, E) M B 1} (h : IsParallel A A p) (k : ℕ) :
    Submodule.Quotient.mk (complexTraceForm T hT h k) = traceClass T hT hp k := by
  apply (complexDeRhamParts E M (2 * k)).injective
  rw [traceClass, parts_mk_complexTraceForm, parts_mk_complexTraceForm, mk_traceForm _ _ hp,
    mk_traceForm _ _ hp]
  rfl

theorem parts_traceClass {p : SmoothForm 𝓘(ℝ, E) M B 0} (hp : mulForm p p = p) (k : ℕ) :
    complexDeRhamParts E M (2 * k) (traceClass T hT hp k) =
      (realTraceClass (reTrace T) (reTrace_mul_comm T hT) hp k,
        realTraceClass (imTrace T) (imTrace_mul_comm T hT) hp k) :=
  parts_mk_complexTraceForm T hT _ k

/-- The complex class is natural for smooth maps. -/
theorem pullback_traceClass {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] {f : N → M}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f) {p : SmoothForm 𝓘(ℝ, E) M B 0} (hp : mulForm p p = p)
    (k : ℕ) : complexDeRhamPullback hf (2 * k) (traceClass T hT hp k) =
      traceClass T hT (pullback_idempotent hf hp) k := by
  apply (complexDeRhamParts F N (2 * k)).injective
  rw [complexDeRhamParts_pullback, parts_traceClass, parts_traceClass, map_realTraceClass,
    map_realTraceClass]

/-- The complex class of a sum of orthogonal idempotents. -/
theorem traceClass_sum {ι : Type*} [Fintype ι] {p : ι → SmoothForm 𝓘(ℝ, E) M B 0}
    (hp : ∀ i, mulForm (p i) (p i) = p i) (ho : ∀ i j, i ≠ j → mulForm (p i) (p j) = 0)
    (h1 : ∀ x, ∑ i, (p i).val x 0 = 1) (s : Finset ι)
    (hs : mulForm (∑ i ∈ s, p i) (∑ i ∈ s, p i) = ∑ i ∈ s, p i) (k : ℕ) :
    traceClass T hT hs k = ∑ i ∈ s, traceClass T hT (hp i) k := by
  have hc (f : ι → ComplexDeRham E M (2 * k)) : complexDeRhamParts E M (2 * k) (∑ i ∈ s, f i) =
      ∑ i ∈ s, complexDeRhamParts E M (2 * k) (f i) :=
    map_sum (complexDeRhamParts E M (2 * k)).toAddEquiv.toAddMonoidHom f s
  apply (complexDeRhamParts E M (2 * k)).injective
  rw [parts_traceClass, hc, realTraceClass_sum _ _ hp ho h1 s hs,
    realTraceClass_sum _ _ hp ho h1 s hs, Finset.sum_congr rfl fun i _ ↦
      parts_traceClass T hT (hp i) k]
  exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

/-- An idempotent has rank at most one for the trace `T` if `p b p = T (p b) p`. -/
def IsRankOne (p : SmoothForm 𝓘(ℝ, E) M B 0) : Prop :=
  ∀ x (b : B), p.val x 0 * b * p.val x 0 = T (p.val x 0 * b) • p.val x 0

/-- For an idempotent of rank one the trace forms are the powers of the first one. -/
theorem complexTraceForm_succ {p : SmoothForm 𝓘(ℝ, E) M B 0} (hp : mulForm p p = p)
    (h1 : IsRankOne T p) {A : SmoothForm 𝓘(ℝ, E) M B 1} (h : IsParallel A A p) (k : ℕ) :
    complexTraceForm T hT h (k + 1) =
      complexClosedWedge (complexTraceForm T hT h k) (complexTraceForm T hT h 1) := by
  have hr : mulForm (curvaturePower A p k) p = curvaturePower A p k := by
    rw [curvaturePower_mul_right h, hp]
  have hl : curvaturePower A p k =
      castForm (Nat.zero_add (2 * k)) (mulForm p (curvaturePower A p k)) := by
    conv_lhs => rw [← hp]
    exact curvaturePower_mul_left A p p k
  apply Subtype.ext
  apply Subtype.ext
  ext x v
  have hX (w : Fin (2 * k) → TangentSpace 𝓘(ℝ, E) x) : (curvaturePower A p k).val x w =
      T ((curvaturePower A p k).val x w) • p.val x 0 := by
    have h₁ : (curvaturePower A p k).val x w * p.val x 0 = (curvaturePower A p k).val x w := by
      rw [← mulForm_zero_right_apply, hr]
    have h₂ : p.val x 0 * (curvaturePower A p k).val x w = (curvaturePower A p k).val x w := by
      conv_rhs => rw [hl, SmoothForm.cast_apply, mulForm_zero_left_apply]
      rfl
    have h₃ := h1 x ((curvaturePower A p k).val x w)
    rwa [h₂, h₁] at h₃
  have h1' (w : Fin (2 * 1) → TangentSpace 𝓘(ℝ, E) x) :
      (complexTraceForm T hT h 1).val.val x w = T (p.val x 0 * (curvature A).val x w) := by
    rw [complexTraceForm_apply]
    exact congrArg T (mulForm_zero_left_apply p (curvature A) x w)
  rw [complexTraceForm_apply]
  change T ((mulForm (curvaturePower A p k) (curvature A)).val x v) =
    (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (complexTraceForm T hT h k).val
      (complexTraceForm T hT h 1).val).val x v
  rw [SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply,
    RoughForm.wedgeWith_apply]
  have hreal (r : ℝ) (b : B) : T (r • b) = r • T b := (T.restrictScalars ℝ).map_smul r b
  rw [hreal, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  have ht : T ((ContinuousLinearMap.mul ℝ B) ((curvaturePower A p k).val x
        fun i ↦ v (σ (Fin.castAdd (2 * 1) i)))
      ((curvature A).val x fun j ↦ v (σ (Fin.natAdd (2 * k) j)))) =
      (ContinuousLinearMap.mul ℝ ℂ) ((complexTraceForm T hT h k).val.val x
        fun i ↦ v (σ (Fin.castAdd (2 * 1) i)))
      ((complexTraceForm T hT h 1).val.val x fun j ↦ v (σ (Fin.natAdd (2 * k) j))) := by
    rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', h1',
      complexTraceForm_apply]
    conv_lhs => rw [hX]
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rw [hσ, one_smul, one_smul]
    exact ht
  · rw [hσ, Units.neg_smul, Units.neg_smul, one_smul, one_smul, map_neg]
    exact congrArg _ ht

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- For an idempotent of rank one the classes are the powers of the first one. -/
theorem traceClass_succ {p : SmoothForm 𝓘(ℝ, E) M B 0} (hp : mulForm p p = p)
    (h1 : IsRankOne T p) (k : ℕ) : traceClass T hT hp (k + 1) =
      complexDeRhamProduct E M (2 * k) (2 * 1) (traceClass T hT hp k) (traceClass T hT hp 1) := by
  rw [traceClass, traceClass, traceClass, complexDeRhamProduct_mk]
  exact congrArg _ (complexTraceForm_succ T hT hp h1 _ k)

end Complex

end IndexInterop.ChernWeil
