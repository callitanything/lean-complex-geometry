module

public import ComplexGeometryHRR.ChernWeil.EmbeddedFlag
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Smooth embeddings of complex vector bundles

A smooth complex vector bundle on a compact manifold is a smooth direct summand of a product with a
Hermitian space.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open AtiyahSinger Bundle Filter
open scoped Bundle Manifold ContDiff Topology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  (E : M → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace G E)]
  [FiberBundle G E] [VectorBundle ℂ G E]

/-- A section is smooth at a point. -/
abbrev SmoothSectionAt (s : ∀ x, E x) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, F) ((𝓘(ℝ, F)).prod 𝓘(ℝ, G)) ∞ (fun y ↦ (⟨y, s y⟩ : TotalSpace G E)) x

/-- A smooth family of linear maps from the fibers of a bundle to a fixed space. -/
structure SmoothFiberMap (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] where
  /-- The linear map on each fiber. -/
  toLinear : ∀ x, E x →ₗ[ℂ] W
  smooth : ∀ (s : ∀ x, E x) (x : M), SmoothSectionAt (F := F) (G := G) E s x →
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, W) ∞ (fun y ↦ toLinear y (s y)) x

/-- A bundle as a smooth direct summand of a product, with a model of its fiber. -/
structure SmoothSummand (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- The inclusion of the fibers. -/
  incl : SmoothFiberMap (F := F) (G := G) E V
  /-- The projection to the fibers. -/
  proj : ∀ x, V →ₗ[ℂ] E x
  proj_incl : ∀ x w, proj x (incl.toLinear x w) = w
  smooth_proj : ∀ (v : V) (x : M), SmoothSectionAt (F := F) (G := G) E (fun y ↦ proj y v) x
  /-- An embedding of the model fiber. -/
  modelIncl : G →L[ℂ] V
  /-- A left inverse of the embedding of the model fiber. -/
  modelProj : V →L[ℂ] G
  modelProj_incl : ∀ w, modelProj (modelIncl w) = w

variable [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]

variable {E}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] [VectorBundle ℂ G E] in
theorem smoothSectionAt_iff {s : ∀ x, E x} {x : M} (e : Trivialization G (π G E))
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet) :
    SmoothSectionAt (F := F) (G := G) E s x ↔
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ (fun y ↦ (e ⟨y, s y⟩).2) x :=
  e.contMDiffAt_section_iff hx

omit [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] [VectorBundle ℂ G E] in
/-- The vectors with constant coordinates form a smooth section on the domain of the frame. -/
theorem smoothSectionAt_symm {x : M} (e : Trivialization G (π G E))
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet) (w : G) :
    SmoothSectionAt (F := F) (G := G) E (fun y ↦ e.symm y w) x := by
  refine (smoothSectionAt_iff e hx).mpr ?_
  refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact congrArg Prod.snd (e.apply_mk_symm hy w)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] in
/-- A smooth multiple of a frame, extended by zero. -/
theorem contMDiffAt_cutoff_frame {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ρ)
    (e : Trivialization G (π G E)) [MemTrivializationAtlas e] (hs : tsupport ρ ⊆ e.baseSet)
    {s : ∀ x, E x} {x : M} (h : SmoothSectionAt (F := F) (G := G) E s x) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ (fun y ↦ (ρ y : ℂ) • e.linearMapAt ℂ y (s y)) x := by
  by_cases hx : x ∈ tsupport ρ
  · have hρ' : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (fun y ↦ (ρ y : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x hρ.contMDiffAt
    have hc : ContDiff ℝ ∞ fun p : ℂ × G ↦ p.1 • p.2 :=
      (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := G)).contDiff
    refine (hc.contMDiff.contMDiffAt.comp x (hρ'.prodMk_space
      ((smoothSectionAt_iff e (hs hx)).mp h))).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds (hs hx)] with y hy
    rw [e.linearMapAt_apply, ite_eq_left hy]
    rfl
  · refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_smul]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] [VectorBundle ℂ G E] in
/-- The vectors with constant coordinates, multiplied by a cutoff function. -/
theorem smoothSectionAt_cutoff {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ρ)
    (e : Trivialization G (π G E)) [MemTrivializationAtlas e] (hs : tsupport ρ ⊆ e.baseSet)
    (w : G) (x : M) :
    SmoothSectionAt (F := F) (G := G) E (fun y ↦ ρ y • e.symm y w) x := by
  by_cases hx : x ∈ tsupport ρ
  · exact hρ.contMDiffAt.smul_section (smoothSectionAt_symm e (hs hx) w)
  · refine (contMDiffAt_zeroSection ℝ E (n := ∞) (x := x)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    rfl

omit [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℝ F] in
/-- A smooth family of linear maps is continuous on the total space. -/
theorem SmoothFiberMap.continuous [VectorBundle ℝ G E]
    [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (L : SmoothFiberMap (F := F) (G := G) E W) :
    Continuous fun z : TotalSpace G E ↦ L.toLinear z.proj z.snd := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  let e := trivializationAt G E z₀.proj
  have hz : z₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt G E z₀.proj
  have hp : ContinuousAt (TotalSpace.proj : TotalSpace G E → M) z₀ :=
    (FiberBundle.continuous_proj G E).continuousAt
  let b := Module.finBasis ℂ G
  have hs (i : Fin (Module.finrank ℂ G)) : ContinuousAt (fun z : TotalSpace G E ↦
      L.toLinear z.proj (e.symm z.proj (b i))) z₀ :=
    ContinuousAt.comp (f := (TotalSpace.proj : TotalSpace G E → M))
      (g := fun y ↦ L.toLinear y (e.symm y (b i)))
      (L.smooth _ _ (smoothSectionAt_symm e hz _)).continuousAt hp
  have hc (i : Fin (Module.finrank ℂ G)) :
      ContinuousAt (fun z : TotalSpace G E ↦ b.repr (e z).2 i) z₀ :=
    (b.coord i).toContinuousLinearMap.continuous.continuousAt.comp
      (continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.mpr hz)))
  have ht : ContinuousAt (fun z : TotalSpace G E ↦ ∑ i, b.repr (e z).2 i •
      L.toLinear z.proj (e.symm z.proj (b i))) z₀ :=
    tendsto_finsetSum _ fun i _ ↦ (hc i).smul (hs i)
  refine ht.congr ?_
  filter_upwards [hp.preimage_mem_nhds (e.open_baseSet.mem_nhds hz)] with z hz
  have hw : z.snd = e.symmₗ ℂ z.proj (∑ i, b.repr (e z).2 i • b i) := by
    rw [b.sum_repr, e.symmₗ_apply hz]
    exact (e.symm_proj_apply z hz).symm
  conv_rhs => rw [hw]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, e.symmₗ_apply hz]

variable (F G E) in
/-- Finitely many frames and a subordinate smooth partition of unity. The structure
`SmoothBundlePresentation` of the index library also contains charts and is stated only for
manifolds modeled on `EuclideanSpace ℝ (Fin n)`. -/
structure FramePartition where
  /-- The number of frames. -/
  size : ℕ
  /-- The points at which the frames are taken. -/
  center : Fin size → M
  /-- The functions of the partition. -/
  cutoff : Fin size → M → ℝ
  smooth_cutoff : ∀ j, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (cutoff j)
  support_subset : ∀ j, tsupport (cutoff j) ⊆ (trivializationAt G E (center j)).baseSet
  sum_cutoff : ∀ x, ∑ j, cutoff j x = 1

/-- The frames of a partition. -/
def FramePartition.frame (A : FramePartition F G E) (j : Fin A.size) :
    Trivialization G (π G E) := trivializationAt G E (A.center j)

instance (A : FramePartition F G E) (j : Fin A.size) : MemTrivializationAtlas (A.frame j) :=
  inferInstanceAs (MemTrivializationAtlas (trivializationAt G E (A.center j)))

variable (F G E) in
omit [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [(x : M) → NormedSpace ℂ (E x)]
  [VectorBundle ℂ G E] [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] in
/-- A bundle on a compact manifold has a finite partition with frames. -/
theorem nonempty_framePartition [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [CompactSpace M] :
    Nonempty (FramePartition F G E) := by
  let U (x : M) := (trivializationAt G E x).baseSet
  have ho (x : M) : IsOpen (U x) := (trivializationAt G E x).open_baseSet
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  let f : Fin s.card ≃ s := s.equivFin.symm
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, F) isClosed_univ
    (fun j ↦ U (f j)) (fun j ↦ ho (f j)) fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion.mpr ⟨f.symm ⟨y, hy⟩, by simpa using hxy⟩
  exact ⟨⟨s.card, fun j ↦ f j, fun j ↦ ρ j, fun j ↦ (ρ j).contMDiff, hρ, fun x ↦ by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)⟩⟩

variable (E) in
/-- A smooth bundle on a compact manifold is a direct summand of a product with a space of
dimension at least two. -/
theorem exists_smoothSummand [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
    [CompactSpace M] :
    ∃ N : ℕ, Nonempty (SmoothSummand (F := F) (G := G) E (EuclideanSpace ℂ (Fin (N + 2)))) := by
  obtain ⟨A⟩ := nonempty_framePartition F G E
  let W := (Fin A.size → G) × G
  let N := Module.finrank ℂ W
  let V := EuclideanSpace ℂ (Fin (N + 2))
  obtain ⟨J, hJ⟩ : ∃ J : W →ₗ[ℂ] V, Function.Injective J := by
    refine Module.Free.exists_linearMap_injective_of_rank_lt ?_
    rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show N < N + 2 by omega)
  obtain ⟨K, hK⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  have hKJ (w : W) : K (J w) = w := LinearMap.congr_fun hK w
  let D (x : M) : ℝ := ∑ j, A.cutoff j x ^ 2
  have hD (x : M) : D x ≠ 0 := by
    intro h
    have h0 (j : Fin A.size) : A.cutoff j x = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (A.cutoff j x)).mp h j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have h1 := A.sum_cutoff x
    simp [h0] at h1
  have hDs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun x ↦ (D x)⁻¹ := by
    have h : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ D := contMDiff_finsetSum fun j _ ↦ (A.smooth_cutoff j).pow 2
    exact fun x ↦ ((contDiffAt_inv ℝ (hD x)).contMDiffAt).comp x h.contMDiffAt
  refine ⟨N, ⟨{
    incl := ⟨fun x ↦ J.comp (LinearMap.prod (LinearMap.pi fun j ↦
      (A.cutoff j x : ℂ) • (A.frame j).linearMapAt ℂ x) 0), ?_⟩
    proj := fun x ↦ (((D x)⁻¹ : ℝ) : ℂ) • ∑ j, (A.cutoff j x : ℂ) •
      ((A.frame j).symmₗ ℂ x).comp ((LinearMap.proj j).comp ((LinearMap.fst ℂ _ _).comp K))
    proj_incl := ?_
    smooth_proj := ?_
    modelIncl := (J.comp (LinearMap.inr ℂ _ _)).toContinuousLinearMap
    modelProj := ((LinearMap.snd ℂ _ _).comp K).toContinuousLinearMap
    modelProj_incl := fun w ↦ congrArg Prod.snd (hKJ (0, w)) }⟩⟩
  · intro s x hs
    have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, W) ∞ (fun y ↦ ((fun j ↦ (A.cutoff j y : ℂ) •
        (A.frame j).linearMapAt ℂ y (s y), 0) : W)) x :=
      (contMDiffAt_pi_module_iff.mpr fun j ↦
        contMDiffAt_cutoff_frame (A.smooth_cutoff j) (A.frame j)
        (A.support_subset j) hs).prodMk_space contMDiffAt_const
    exact (J.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x hc
  · intro x w
    change (((D x)⁻¹ : ℝ) : ℂ) • (∑ j, (A.cutoff j x : ℂ) • ((A.frame j).symmₗ ℂ x).comp
      ((LinearMap.proj j).comp ((LinearMap.fst ℂ _ _).comp K))) (J (fun j ↦ (A.cutoff j x : ℂ) •
        (A.frame j).linearMapAt ℂ x w, 0)) = w
    have hj (j : Fin A.size) : (A.cutoff j x : ℂ) • (A.frame j).symmₗ ℂ x
        ((K (J (fun j ↦ (A.cutoff j x : ℂ) • (A.frame j).linearMapAt ℂ x w, 0))).1 j) =
          ((A.cutoff j x ^ 2 : ℝ) : ℂ) • w := by
      rw [hKJ, map_smul, smul_smul]
      by_cases h : A.cutoff j x = 0
      · simp [h]
      · have hx : x ∈ (A.frame j).baseSet := A.support_subset j (subset_tsupport _ h)
        rw [(A.frame j).symmₗ_linearMapAt hx, ← Complex.ofReal_mul, ← sq]
    rw [LinearMap.sum_apply]
    refine (congrArg _ ((Finset.sum_congr rfl fun j _ ↦ hj j).trans
      (Finset.sum_smul).symm)).trans ?_
    rw [← Complex.ofReal_sum, smul_smul, ← Complex.ofReal_mul]
    change (((D x)⁻¹ * D x : ℝ) : ℂ) • w = w
    rw [inv_mul_cancel₀ (hD x), Complex.ofReal_one, one_smul]
  · intro v x
    have h : SmoothSectionAt (F := F) (G := G) E (fun y ↦ (D y)⁻¹ • ∑ j,
        A.cutoff j y • (A.frame j).symm y ((K v).1 j)) x :=
      hDs.contMDiffAt.smul_section (ContMDiffAt.sum_section fun j _ ↦
        smoothSectionAt_cutoff (A.smooth_cutoff j) (A.frame j)
          (A.support_subset j) _ x)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    refine congrArg (fun w : E y ↦ (⟨y, w⟩ : TotalSpace G E)) ?_
    refine congrArg (fun w : E y ↦ (D y)⁻¹ • w) ((LinearMap.sum_apply _ _ _).trans ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (A.cutoff j y : ℂ) • (A.frame j).symmₗ ℂ y ((K v).1 j) = _
    by_cases h : A.cutoff j y = 0
    · rw [h, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [(A.frame j).symmₗ_apply (A.support_subset j (subset_tsupport _ h))]
      rfl

end IndexInterop.ChernWeil
