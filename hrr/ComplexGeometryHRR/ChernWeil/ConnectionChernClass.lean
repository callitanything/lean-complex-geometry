module

public import ComplexGeometryHRR.ChernWeil.ChernForm

/-!
# Chern classes of a connection

Let `∇` be a smooth complex linear connection on a smooth complex vector bundle `E` of rank `r` over
a compact Hausdorff manifold. In a frame, let `Γ` be its connection matrix and `Ω = dΓ + Γ ∧ Γ` its curvature.
The forms `tr ((i/2π Ω)^k)` do not depend on the frame and are closed. Newton's identities give the
Chern forms `cₖ(∇)` of the connection. Their classes are the images of the topological Chern classes
of `E` in positive degree. The de Rham comparison uses a model and manifold in `Type`, and the
finite-rank integral Chern class uses the same universe for the base and fibers.
-/

public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open Filter TopologicalSpace
open scoped Bundle Manifold ContDiff Topology

section IntegralClass

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (r : ℕ) (V : X → Type u) [∀ x, NormedAddCommGroup (V x)]
  [∀ x, NormedSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) V]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) V]

/-- The integral Chern class of a finite-rank complex vector bundle over a paracompact
Hausdorff space. The continuous Hermitian metric used in its construction is chosen internally. -/
@[expose] def integralChernClass (k : ℕ) : singularCohomology ℤ X (2 * k) := by
  letI := modelTopology (EuclideanSpace ℂ (Fin r)) V
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) V
  exact chernClass r V (Classical.choice (nonempty_continuousHermitianMetric V)) k

/-- Over a paracompact Hausdorff space, the integral Chern class agrees with the class
constructed using any continuous Hermitian metric on the original bundle. -/
theorem integralChernClass_eq_chernClass
    (h : @ContinuousHermitianMetric X _ V _ _
      (modelTopology (EuclideanSpace ℂ (Fin r)) V)) (k : ℕ) :
    integralChernClass r V k = chernClass r V h k :=
  chernClass_metric_independent r V _ h k

end IntegralClass

/-- The first power of the curvature. -/
theorem curvaturePower_one {F N B : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [NormedRing B]
    [NormedAlgebra ℝ B] (A : SmoothForm 𝓘(ℝ, F) N B 1) :
    curvaturePower A (SmoothForm.ofFunction (ContMDiffMap.const 1)) 1 = curvature A := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  refine (mulForm_zero_left_apply _ (curvature A) x v).trans ?_
  have h1 : (SmoothForm.ofFunction (I := 𝓘(ℝ, F)) (M := N) (ContMDiffMap.const (1 : B))).val x 0 =
      1 := congrFun (SmoothForm.ofFunction_apply_zero _) x
  exact (congrArg (· * _) h1).trans (one_mul _)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  {E : M → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace G E)]
  [FiberBundle G E] [VectorBundle ℂ G E]
  [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]

variable (cov : CovariantDerivative 𝓘(ℝ, F) G E)
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The form `tr ((i/2π Ω)^k)` on the domain of a frame, where `Ω` is the curvature matrix. -/
@[expose] def localPowerForm (e : Trivialization G (π G E))
    [MemTrivializationAtlas e] (k : ℕ) :
    SmoothForm 𝓘(ℝ, F) (frameDomain e) ℂ (2 * k) :=
  (Complex.I / (2 * Real.pi)) ^ k • SmoothForm.mapCoeff (realTrace G)
    (curvaturePower (frameConnectionForm cov e) (SmoothForm.ofFunction (ContMDiffMap.const 1)) k)

/-- A closed form is the power sum of degree `2k` of the connection if it is `tr ((i/2π Ω)^k)` in
every frame. -/
@[expose] def IsPowerForm (k : ℕ) (θ : complexClosedForms F M (2 * k)) : Prop :=
  ∀ (e : Trivialization G (π G E))
    [MemTrivializationAtlas e], SmoothForm.mpullback (frameInclusion (F := F) e)
      (frameInclusion (F := F) e).contMDiff θ.val = localPowerForm cov e k

/-- The trace form of the ambient connection of a direct summand. -/
@[expose] def summandPowerForm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (P : SmoothSummand (F := F) (G := G) E V)
    (hc : IsComplexLinear cov) (k : ℕ) :
    complexClosedForms F M (2 * k) :=
  (Complex.I / (2 * Real.pi)) ^ k • complexTraceForm (endTrace V) (endTrace_mul_comm V)
    (isParallel_ambientConnection P cov hc) k

theorem isPowerForm_summandPowerForm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (P : SmoothSummand (F := F) (G := G) E V)
    (hc : IsComplexLinear cov) (k : ℕ) :
    IsPowerForm cov k (summandPowerForm cov P hc k) := by
  intro e _
  have h := pullback_trace_ambientConnection P cov e hc k
  refine Eq.trans ?_ (congrArg (((Complex.I / (2 * Real.pi)) ^ k) • ·) h)
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.mpullback_apply]
  change _ = (Complex.I / (2 * Real.pi)) ^ k • (SmoothForm.mpullback _ _ _).val x v
  rw [SmoothForm.mpullback_apply]
  rfl

/-- The frames determine the form. -/
theorem IsPowerForm.unique {k : ℕ}
    {θ θ' : complexClosedForms F M (2 * k)} (h : IsPowerForm cov k θ)
    (h' : IsPowerForm cov k θ') : θ = θ' := by
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
  let e := trivializationAt G E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt G E x
  have hs : Function.Surjective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (frameInclusion (F := F) e) ⟨x, hx⟩) :=
    fun w ↦ ⟨w, TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, F)) (U := frameDomain e)
      ⟨x, hx⟩ w⟩
  choose g hg using hs
  have hp := congrArg (fun ψ : SmoothForm 𝓘(ℝ, F) (frameDomain e) ℂ (2 * k) ↦
    ψ.val ⟨x, hx⟩ (fun i ↦ g (v i))) ((h e).trans (h' e).symm)
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply] at hp
  have hv : (fun i ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (frameInclusion (F := F) e) ⟨x, hx⟩ (g (v i))) = v :=
    funext fun i ↦ hg (v i)
  exact ((congrArg (θ.val.val x) hv).symm.trans hp).trans (congrArg (θ'.val.val x) hv)

section Compact

variable [CompactSpace M] (hc : IsComplexLinear cov)

include hc in
/-- There is exactly one closed form that is `tr ((i/2π Ω)^k)` in every frame. -/
theorem existsUnique_isPowerForm (k : ℕ) : ∃! θ, IsPowerForm cov k θ := by
  obtain ⟨N, ⟨P⟩⟩ := exists_smoothSummand (F := F) (G := G) E
  exact ⟨_, isPowerForm_summandPowerForm cov P hc k, fun θ h ↦
    h.unique cov (isPowerForm_summandPowerForm cov P hc k)⟩

/-- The closed form that is `tr ((i/2π Ω)^k)` in every frame. -/
@[expose] def connectionPowerForm (k : ℕ) : complexClosedForms F M (2 * k) :=
  (existsUnique_isPowerForm cov hc k).choose

/-- The defining property of the power sums. -/
theorem isPowerForm_connectionPowerForm (k : ℕ) :
    IsPowerForm cov k (connectionPowerForm cov hc k) :=
  (existsUnique_isPowerForm cov hc k).choose_spec.1

/-- The `k`-th Chern form of a smooth complex linear connection on a bundle over a compact Hausdorff
manifold. It is defined by Newton's identities from the power sums `tr ((i/2π Ω)^k)`. By
`det_curvature_eq_connectionChernForm` it is the part of degree `2k` of `det (1 + i/2π Ω)` in every
frame. -/
@[expose] def connectionChernForm (k : ℕ) : complexClosedForms F M (2 * k) :=
  newtonForm (connectionPowerForm cov hc) k

/-- The form of degree zero is the constant one. -/
theorem connectionChernForm_zero : connectionChernForm cov hc 0 = closedOne _ M :=
  newtonForm_zero _

/-- The first Chern form of a smooth complex linear connection over a compact Hausdorff manifold is
`i/2π tr Ω` in every frame. -/
theorem connectionChernForm_one
    (e : Trivialization G (π G E))
    [MemTrivializationAtlas e] : SmoothForm.mpullback (frameInclusion (F := F) e)
      (frameInclusion (F := F) e).contMDiff (connectionChernForm cov hc 1).val =
        (Complex.I / (2 * Real.pi)) • SmoothForm.mapCoeff (realTrace G)
          (curvature (frameConnectionForm cov e)) := by
  rw [connectionChernForm, newtonForm_one, isPowerForm_connectionPowerForm cov hc 1 e,
    localPowerForm, pow_one, curvaturePower_one]

/-- The class of the power sum of degree `2k` is the trace class of the projection. -/
theorem evenDeRhamClass_connectionPowerForm {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (P : SmoothSummand (F := F) (G := G) E V)
    (k : ℕ) : evenDeRhamClass k (connectionPowerForm cov hc k) =
      powerClass P.projection P.projection_mul_self k := by
  rw [(isPowerForm_connectionPowerForm cov hc k).unique cov
    (isPowerForm_summandPowerForm cov P hc k)]
  have h := mk_complexTraceForm (endTrace V) (endTrace_mul_comm V)
    (mulForm_ofFunction P.projection_mul_self) (isParallel_ambientConnection P cov hc) k
  rw [powerClass, ← h]
  rfl

end Compact

section Comparison

variable {r : ℕ} {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℝ (EuclideanSpace ℂ (Fin r)) E]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℂ (Fin r)) E 𝓘(ℝ, F)]

/-- The embedding of a bundle given by a smooth direct summand. -/
@[expose] def SmoothSummand.embedding {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : SmoothSummand (F := F) (G := EuclideanSpace ℂ (Fin r)) E V) :
    BundleEmbedding (r := r) E V where
  toLinear := P.incl.toLinear
  injective x := Function.LeftInverse.injective (P.proj_incl x)
  continuous := P.incl.continuous

variable (cov : CovariantDerivative 𝓘(ℝ, F) (EuclideanSpace ℂ (Fin r)) E)
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] [CompactSpace M]
  (hc : IsComplexLinear cov)

/-- **Chern–Weil.** On a compact Hausdorff manifold, the class of the Chern form of a smooth
complex connection is the complex image of the integral Chern class in positive degree. -/
theorem deRhamSingular_connectionChernForm {k : ℕ} (hk : k ≠ 0) :
    deRhamSingular F M (2 * k)
      (Submodule.Quotient.mk (connectionChernForm cov hc k)) =
        complexClass (integralChernClass r E k) := by
  obtain ⟨N, ⟨P⟩⟩ := exists_smoothSummand (F := F) (G := EuclideanSpace ℂ (Fin r)) E
  have hg : IsProjectionOnto P.embedding P.projection :=
    { apply_toLinear := fun x w ↦ congrArg (P.incl.toLinear x) (P.proj_incl x w)
      mem_range := fun x v ↦ ⟨P.proj x v, rfl⟩ }
  have hV : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin (N + 2))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have h0 : complexChern (E := E) P.embedding.metric 0 = 1 := by
    rw [complexChern, chernClass_zero, evenClass_one]
  have hn := evenDeRhamClass_newtonForm (connectionPowerForm cov hc)
    (complexChern P.embedding.metric) h0 (fun k ↦ by
      rw [newton_chern_powerClass hg hV k]
      refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_)
      exact (evenDeRhamClass_connectionPowerForm cov hc P a.2).symm) hk
  have hi := congrArg (singularEvenCohomologyComponent ℂ M k) hn
  rw [complexChern, evenClass, singularEvenCohomologyComponent_of,
    ← integralChernClass_eq_chernClass r E P.embedding.metric k] at hi
  exact (singularEvenCohomologyComponent_of ℂ k _).symm.trans hi

/-- For a smooth complex linear connection on a compact Hausdorff manifold, the period of a
positive-degree Chern form over an integral cycle equals the evaluation of the corresponding
integral Chern class on that cycle. -/
theorem period_connectionChernForm {k : ℕ} (hk : k ≠ 0) (z : (chains M).cycles (2 * k)) :
    complexDeRhamPeriodEquiv F M (2 * k)
      (Submodule.Quotient.mk (connectionChernForm cov hc k)) (cycleClass z) =
        (integralValue (integralChernClass r E k) (cycleClass z) : ℂ) := by
  rw [← cycleValue_deRhamSingular, deRhamSingular_connectionChernForm cov hc hk,
    cycleValue_complexClass]

end Comparison

end IndexInterop.ChernWeil
