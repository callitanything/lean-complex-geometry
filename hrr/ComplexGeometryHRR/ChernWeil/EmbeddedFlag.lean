module

public import ComplexGeometryHRR.ChernWeil.LinesSum
public import AtiyahSinger.Topology.ChernClass
import AtiyahSinger.Geometry.SmoothBundlePullback

/-!
# Flags of an embedded bundle

A complex vector bundle embedded in a product with a Hermitian space has the metric of the space.
The lines of its orthogonal flags are lines in the space, and their first Chern classes are pulled
back from projective space.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open scoped Bundle InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {r : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]

/-- A continuous embedding of a bundle in a product. -/
structure BundleEmbedding (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- The linear maps of fibers. -/
  toLinear : ∀ x, E x →ₗ[ℂ] V
  /-- The maps of fibers are injective. -/
  injective : ∀ x, Function.Injective (toLinear x)
  /-- The map of total spaces is continuous. -/
  continuous : Continuous fun z : TotalSpace (EuclideanSpace ℂ (Fin r)) E ↦ toLinear z.proj z.snd

variable {E} (ι : BundleEmbedding (r := r) E V)

attribute [local instance] hermitianFlagTopology hermitianFlagLineTopology sumTopology

/-- The metric of the ambient space on the bundle. -/
def BundleEmbedding.metric : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    ContinuousHermitianMetric E :=
  letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
  { toCore := fun x ↦
      { inner := fun u v ↦ ⟪ι.toLinear x u, ι.toLinear x v⟫_ℂ
        conj_inner_symm := fun u v ↦ inner_conj_symm _ _
        re_inner_nonneg := fun u ↦ inner_self_nonneg
        add_left := fun u v w ↦ by rw [map_add, inner_add_left]
        smul_left := fun u v c ↦ by rw [map_smul, inner_smul_left]
        definite := fun u h ↦ ι.injective x (by
          rw [map_zero]
          exact inner_self_eq_zero.mp h) }
    continuous_pairing := by
      have hc : Continuous fun z : TotalSpace Unit E ↦ ι.toLinear z.proj z.snd :=
        ι.continuous.comp (continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin r)) E)
      have h₁ : Continuous fun z : TotalSpace Unit (E ×ᵇ E) ↦
          ((⟨z.proj, z.snd.1⟩ : TotalSpace Unit E), (⟨z.proj, z.snd.2⟩ : TotalSpace Unit E)) :=
        continuous_induced_dom
      exact (hc.comp (continuous_fst.comp h₁)).inner (hc.comp (continuous_snd.comp h₁))
    isFiniteRank := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E }

variable (i : Fin r)

/-- The flags of the embedded bundle. -/
abbrev BundleEmbedding.Flags : Type := HermitianFlagBundle r E ι.metric

theorem exists_flagVector (y : ι.Flags) : ∃ s : E y.1, y.2.val i s = s ∧ s ≠ 0 := by
  have hf : Module.finrank ℂ (LinearMap.range (y.2.val i).toLinearMap) = 1 := y.2.property.2.1 i
  have : Nontrivial (LinearMap.range (y.2.val i).toLinearMap) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨⟨s, w, hw⟩, hs⟩ := exists_ne (0 : LinearMap.range (y.2.val i).toLinearMap)
  refine ⟨s, ?_, fun h ↦ hs (Subtype.ext h)⟩
  rw [← hw]
  exact DFunLike.congr_fun (y.2.property.1 i) w

/-- A nonzero vector in the `i`-th line of a flag. -/
def flagVector (y : ι.Flags) : E y.1 := (exists_flagVector ι i y).choose

/-- The `i`-th line of a flag as a line of the ambient space. -/
def flagPoint (y : ι.Flags) : LineSpace V :=
  linePoint (ι.toLinear y.1 (flagVector ι i y)) fun h ↦
    (exists_flagVector ι i y).choose_spec.2 (ι.injective y.1 (h.trans (map_zero _).symm))

/-- A line of a flag is spanned by its vector. -/
theorem mem_flagLine (y : ι.Flags) (w : E y.1) :
    ∃ c : ℂ, y.2.val i w = c • flagVector ι i y := by
  have hs := (exists_flagVector ι i y).choose_spec
  have hf : Module.finrank ℂ (LinearMap.range (y.2.val i).toLinearMap) = 1 := y.2.property.2.1 i
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨flagVector ι i y, flagVector ι i y, hs.1⟩ : LinearMap.range (y.2.val i).toLinearMap)
      fun h ↦ hs.2 (congrArg Subtype.val h)).mp hf ⟨y.2.val i w, w, rfl⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem continuous_flagPoint : Continuous (flagPoint ι i) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  suffices h : ContinuousAt (fun y ↦ (flagPoint ι i y).val) y₀ by
    have hi : Topology.IsInducing (Subtype.val : LineSpace V → End V) := ⟨rfl⟩
    exact hi.continuousAt_iff.mpr h
  let F := EuclideanSpace ℂ (Fin r)
  let e := trivializationAt F E y₀.1
  have he : y₀.1 ∈ e.baseSet := mem_baseSet_trivializationAt F E y₀.1
  let s₀ := flagVector ι i y₀
  have hs₀ : y₀.2.val i s₀ = s₀ ∧ s₀ ≠ 0 := (exists_flagVector ι i y₀).choose_spec
  let w (x : X) : E x := e.symm x (e ⟨y₀.1, s₀⟩).2
  have hw₀ : w y₀.1 = s₀ := e.symm_apply_apply_mk he s₀
  have hπ : Continuous (fun y : ι.Flags ↦ y.1) := (hermitianFlagProjection r E ι.metric).continuous
  have hw : ContinuousAt (fun y : ι.Flags ↦ (⟨y.1, w y.1⟩ : TotalSpace F E)) y₀ := by
    have hc : ContinuousAt (fun y : ι.Flags ↦ (y.1, (e ⟨y₀.1, s₀⟩).2)) y₀ :=
      hπ.continuousAt.prodMk continuousAt_const
    have hm : (y₀.1, (e ⟨y₀.1, s₀⟩).2) ∈ e.target := e.mem_target.mpr he
    have ht := ContinuousAt.comp (f := fun y : ι.Flags ↦ (y.1, (e ⟨y₀.1, s₀⟩).2))
      (e.toOpenPartialHomeomorph.continuousAt_symm hm) hc
    refine ht.congr ?_
    filter_upwards [hπ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
    exact (e.mk_symm hy _).symm
  have hP : ContinuousAt (fun y : ι.Flags ↦
      (⟨y.1, y.2.val i⟩ : TotalSpace (F →L[ℂ] F) (fun x ↦ E x →L[ℂ] E x))) y₀ := by
    have h : Continuous (fun p : ι.Flags ↦ (p.1, fun i : Fin r ↦
      (⟨p.1, p.2.val i⟩ : TotalSpace (F →L[ℂ] F) (fun x ↦ E x →L[ℂ] E x)))) :=
      continuous_induced_dom
    exact ((continuous_apply i).comp (continuous_snd.comp h)).continuousAt
  have hPw : ContinuousAt (fun y : ι.Flags ↦
      (⟨y.1, y.2.val i (w y.1)⟩ : TotalSpace F E)) y₀ := hP.clm_bundle_apply hw
  have hσ : ContinuousAt (fun y : ι.Flags ↦ ι.toLinear y.1 (y.2.val i (w y.1))) y₀ :=
    ι.continuous.continuousAt.comp hPw
  have hσ₀ : ι.toLinear y₀.1 (y₀.2.val i (w y₀.1)) ≠ 0 := by
    have he₀ : y₀.2.val i (w y₀.1) = s₀ := (congrArg (y₀.2.val i) hw₀).trans hs₀.1
    exact fun h ↦ hs₀.2 (he₀.symm.trans (ι.injective y₀.1 (h.trans (map_zero _).symm)))
  have hl := ContinuousAt.comp (f := fun y : ι.Flags ↦ ι.toLinear y.1 (y.2.val i (w y.1)))
    (contDiffAt_lineProjection hσ₀).continuousAt hσ
  refine hl.congr ?_
  filter_upwards [hσ.eventually_ne hσ₀] with y hy
  obtain ⟨c, hc⟩ := mem_flagLine ι i y (w y.1)
  change lineProjection (ι.toLinear y.1 (y.2.val i (w y.1))) = lineProjection _
  rw [hc, map_smul]
  refine lineProjection_smul fun h0 ↦ hy ?_
  rw [hc, h0, zero_smul, map_zero]

/-- The lines of the flags as a continuous map to projective space. -/
def flagLineMap : C(ι.Flags, LineSpace V) := ⟨flagPoint ι i, continuous_flagPoint ι i⟩

/-- The vector of a flag line in the ambient space. -/
def ambientVector (y : ι.Flags) : V := ι.toLinear y.1 (flagVector ι i y)

theorem ambientVector_ne_zero (y : ι.Flags) : ambientVector ι i y ≠ 0 := fun h ↦
  (exists_flagVector ι i y).choose_spec.2 (ι.injective y.1 (h.trans (map_zero _).symm))

theorem flagPoint_val (y : ι.Flags) :
    (flagPoint ι i y).val = lineProjection (ambientVector ι i y) := rfl

theorem lineProjection_self {s : V} (hs : s ≠ 0) (c : ℂ) : lineProjection s (c • s) = c • s := by
  rw [lineProjection_apply, inner_smul_right, mul_left_comm, inv_norm_sq_mul_inner hs, mul_one]

theorem flagPoint_apply (y : ι.Flags) (w : E y.1) :
    (flagPoint ι i y).val (ι.toLinear y.1 (y.2.val i w)) = ι.toLinear y.1 (y.2.val i w) := by
  obtain ⟨c, hc⟩ := mem_flagLine ι i y w
  rw [hc, map_smul, flagPoint_val]
  exact lineProjection_self (ambientVector_ne_zero ι i y) c

/-- The vectors of different lines of a flag are orthogonal. -/
theorem inner_ambientVector {i j : Fin r} (hij : i ≠ j) (y : ι.Flags) :
    ⟪ambientVector ι i y, ambientVector ι j y⟫_ℂ = 0 := by
  have hi := (exists_flagVector ι i y).choose_spec.1
  have hj := (exists_flagVector ι j y).choose_spec.1
  have hs := y.2.property.2.2.2.2 i (flagVector ι i y) (flagVector ι j y)
  have h0 : y.2.val i (flagVector ι j y) = 0 := by
    have h := DFunLike.congr_fun (y.2.property.2.2.1 i j hij) (flagVector ι j y)
    change y.2.val i (y.2.val j (flagVector ι j y)) = 0 at h
    exact (congrArg (y.2.val i) hj.symm).trans h
  change ⟪ι.toLinear y.1 (y.2.val i (flagVector ι i y)), ι.toLinear y.1 (flagVector ι j y)⟫_ℂ =
    ⟪ι.toLinear y.1 (flagVector ι i y), ι.toLinear y.1 (y.2.val i (flagVector ι j y))⟫_ℂ at hs
  rw [h0, map_zero, inner_zero_right] at hs
  exact (congrArg (fun w ↦ ⟪ι.toLinear y.1 w, ambientVector ι j y⟫_ℂ) hi.symm).trans hs

variable [FiniteDimensional ℂ V]

attribute [local instance] HermitianProjectiveSpace.tautologicalLineTopology
  isFiniteRank_hermitianFlagLine

omit [FiniteDimensional ℂ V] in
/-- The first Chern class of a flag line is pulled back from projective space. -/
theorem flagChernRoot_eq : flagChernRoot r E ι.metric i =
    singularCohomologyPullback ℤ (flagLineMap ι i) 2
      (HermitianProjectiveSpace.tautologicalChernRoot V) := by
  let q := flagLineMap ι i
  let L := HermitianFlagLine r E ι.metric i
  let G := pulledLine q
  have hm (y : ι.Flags) (w : L y) :
      ι.toLinear y.1 w.val ∈ LinearMap.range (q y).val.toLinearMap := by
    obtain ⟨w, w', rfl⟩ := w
    exact ⟨_, flagPoint_apply ι i y w'⟩
  let f (y : ι.Flags) : L y →ₗ[ℂ] G y :=
    ((ι.toLinear y.1).comp (Submodule.subtype _)).codRestrict _ (hm y)
  have hf : Continuous fun z : TotalSpace Unit L ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace Unit G) := by
    have hp : Continuous fun z : TotalSpace Unit L ↦ z.proj := continuous_proj (E := L)
    let := modelTopology (EuclideanSpace ℂ (Fin r)) E
    have h₁ : Continuous fun z : TotalSpace Unit L ↦ (⟨z.proj, z.snd.val⟩ :
        TotalSpace Unit ((hermitianFlagProjection r E ι.metric : ι.Flags → X) *ᵖ E)) :=
      continuous_induced_dom
    have h₂ : Continuous fun z : TotalSpace Unit L ↦ (⟨z.proj.1, z.snd.val⟩ : TotalSpace Unit E) :=
      continuous_snd.comp ((inducing_pullbackTotalSpaceEmbedding Unit E
        (hermitianFlagProjection r E ι.metric)).continuous.comp h₁)
    have h₃ : Continuous fun z : TotalSpace Unit L ↦ ι.toLinear z.proj.1 z.snd.val :=
      ι.continuous.comp ((continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin r)) E).comp h₂)
    refine (inducing_pullbackTotalSpaceEmbedding Unit
      (HermitianProjectiveSpace.TautologicalLine V) q).continuous_iff.mpr ?_
    exact hp.prodMk (continuous_induced_rng.mpr ((q.continuous.comp hp).prodMk h₃))
  let F : Hom L G := ⟨f, hf⟩
  have hr (y : ι.Flags) : Module.finrank ℂ (G y) = 1 := (q y).property.2.1
  have hb (y : ι.Flags) : Function.Bijective (F.linearMap y) := by
    have hrL : Module.finrank ℂ (L y) = 1 := y.2.property.2.1 i
    have : FiniteDimensional ℂ (L y) := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ (G y) := Module.finite_of_finrank_pos (by rw [hr]; exact one_pos)
    have hi : Function.Injective (F.linearMap y) := fun a b h ↦
      Subtype.ext (ι.injective y.1 (congrArg Subtype.val h))
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hrL.trans (hr y).symm)).mp hi⟩
  let : IsFiniteRank (X := LineSpace V) (HermitianProjectiveSpace.TautologicalLine V) :=
    HermitianProjectiveSpace.isFiniteRank_tautologicalLine V
  have hG : IsFiniteRank G := isFiniteRank_pullback q
  let e := F.toIso hb
  let : ∀ x, NormedAddCommGroup (G x) := fun x ↦
    inferInstanceAs (NormedAddCommGroup (LinearMap.range (q x).val.toLinearMap))
  let : ∀ x, NormedSpace ℂ (G x) := fun x ↦
    inferInstanceAs (NormedSpace ℂ (LinearMap.range (q x).val.toLinearMap))
  let : IsFiniteRank G := isFiniteRank_pullback q
  exact (firstChernClass_eq_of_iso _ (fun y : ι.Flags ↦ y.2.property.2.1 i) hr e).trans
    (firstChernClass_pullback _ (fun P : LineSpace V ↦ P.property.2.1) q)

omit [FiniteDimensional ℂ V] in
/-- The projections onto the lines of a flag are orthogonal. -/
theorem flagPoint_mul (i j : Fin r) (hij : i ≠ j) (y : ι.Flags) :
    (flagPoint ι i y).val * (flagPoint ι j y).val = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change lineProjection (ambientVector ι i y) (lineProjection (ambientVector ι j y) v) = 0
  rw [lineProjection_apply (ambientVector ι j y), map_smul, lineProjection_apply,
    inner_ambientVector ι hij, mul_zero, zero_smul, smul_zero]

omit [FiniteDimensional ℂ V] in
theorem sum_apply_vector (y : ι.Flags) (v : V) :
    (∑ i, (flagPoint ι i y).val) v = ∑ i, lineProjection (ambientVector ι i y) v :=
  sum_apply _ _ _

omit [FiniteDimensional ℂ V] in
/-- The projection onto the sum of the lines fixes the bundle. -/
theorem sum_flagPoint_apply (y : ι.Flags) (w : E y.1) :
    (∑ i, (flagPoint ι i y).val) (ι.toLinear y.1 w) = ι.toLinear y.1 w := by
  have hw : w = ∑ j, y.2.val j w := by
    have h := DFunLike.congr_fun y.2.property.2.2.2.1 w
    rw [sum_apply] at h
    exact h.symm
  have hi (i : Fin r) : lineProjection (ambientVector ι i y) (ι.toLinear y.1 w) =
      ι.toLinear y.1 (y.2.val i w) := by
    conv_lhs => rw [hw, map_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · exact flagPoint_apply ι i y w
    · intro j _ hj
      obtain ⟨c, hc⟩ := mem_flagLine ι j y w
      rw [hc, map_smul, map_smul, lineProjection_apply]
      change c • (_ * ⟪ambientVector ι i y, ambientVector ι j y⟫_ℂ) • _ = 0
      rw [inner_ambientVector ι hj.symm, mul_zero, zero_smul, smul_zero]
    · simp
  rw [sum_apply_vector, Finset.sum_congr rfl fun i _ ↦ hi i, ← map_sum, ← hw]

omit [FiniteDimensional ℂ V] in
theorem sum_flagPoint_mem (y : ι.Flags) (v : V) :
    ∃ w : E y.1, (∑ i, (flagPoint ι i y).val) v = ι.toLinear y.1 w := by
  refine ⟨∑ i, ((((‖ambientVector ι i y‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪ambientVector ι i y, v⟫_ℂ) •
    flagVector ι i y, ?_⟩
  rw [sum_apply_vector, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineProjection_apply, map_smul]
  rfl

end IndexInterop.ChernWeil
