module

public import ComplexGeometry.Topology.Period.Cocycle.PeriodBoundary
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Composition

/-!
# Path connectivity off analytic zero sets

In a convex open set any two nonzero values can be joined in the
complement by moving within the complex line through their points.
Only isolation of zeros in one variable is needed.
-/

public section

open Set Filter Topology Function Metric
open scoped Topology

namespace ComplexGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem pathConnected_punctured_ball (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball x r \ {x}) := by
  let b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall x r
  have hb : IsOpenEmbedding b := b.isOpenEmbedding (by simp [b])
  have ht : b '' (univ : Set ℂ) = ball x r := by
    simpa [b, OpenPartialHomeomorph.univBall_target _ hr] using b.image_source_eq_target
  have h := isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num : 1 < Module.rank ℝ ℂ) 0
  have hi : b '' ({0}ᶜ : Set ℂ) = ball x r \ {x} := by
    rw [show ({0}ᶜ : Set ℂ) = univ \ {0} by ext; simp, Set.image_sdiff hb.injective, ht]
    simp [b]
  rw [← hi]
  exact h.image hb.continuous

theorem hasConnectedTrace_ne_zero_of_analytic_line {V : Set ℂ} (ho : IsOpen V)
    (hc : IsConnected V) {f : ℂ → F} (hf : AnalyticOnNhd ℂ f V)
    (hn : ∃ z ∈ V, f z ≠ 0) : HasConnectedTrace {z : V | f z.val ≠ 0} := by
  let U := {z : V | f z.val ≠ 0}
  have hu : IsOpen U :=
    isOpen_ne_fun (hf.continuousOn.domRestrict) continuous_const
  have : LocallyPathConnectedSpace V := ho.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace U := hu.locallyPathConnectedSpace
  apply hasConnectedTrace_of_complement hu
  intro z hz W hw
  have hi : ∀ᶠ t in 𝓝[≠] z.val, f t ≠ 0 := by
    by_contra! h
    obtain ⟨w, hV, hn'⟩ := hn
    exact hn' (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hc.isPreconnected
      z.property h hV)
  obtain ⟨S, hs, hs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hi
  have hw' : Subtype.val '' W ∈ 𝓝 z.val :=
    ho.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hw
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hw')
  let T := (Subtype.val : V → ℂ) ⁻¹' ball z.val r
  refine ⟨T, isOpen_ball.preimage continuous_subtypeVal, mem_ball_self hr, fun t ht ↦
    Subtype.val_injective.mem_set_image.mp (hsub ht).2, ?_⟩
  rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_val,
    IsInducing.subtypeVal.isPathConnected_iff]
  have he : (Subtype.val : V → ℂ) '' (U ∩ T) = ball z.val r \ {z.val} := by
    ext t
    constructor
    · rintro ⟨w, ⟨hu', ht⟩, rfl⟩
      exact ⟨ht, fun e ↦ hz (Subtype.ext (show w.val = z.val from e) ▸ hu')⟩
    · rintro ⟨ht, ht'⟩
      obtain ⟨w, _, rfl⟩ := (hsub ht).2
      exact ⟨w, ⟨hs' ⟨(hsub ht).1, ht'⟩, ht⟩, rfl⟩
  rw [he]
  exact pathConnected_punctured_ball _ hr

theorem isPathConnected_ne_zero_of_analytic_line {V : Set ℂ} (ho : IsOpen V)
    (hc : IsConnected V) {f : ℂ → F} (hf : AnalyticOnNhd ℂ f V)
    (hn : ∃ z ∈ V, f z ≠ 0) : IsPathConnected {z ∈ V | f z ≠ 0} := by
  let U := {z : V | f z.val ≠ 0}
  have : LocallyPathConnectedSpace V := ho.locallyPathConnectedSpace
  have h := hasConnectedTrace_ne_zero_of_analytic_line ho hc hf hn
  have : ConnectedSpace V := isConnected_iff_connectedSpace.mp hc
  have hp := (isPathConnected_iff_pathConnectedSpace.mpr h.pathConnected).image
    (continuous_subtypeVal (p := fun z ↦ z ∈ V))
  have he : (Subtype.val : V → ℂ) '' U = {z ∈ V | f z ≠ 0} := by
    ext t
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩,
      fun h ↦ ⟨⟨t, h.1⟩, h.2, rfl⟩⟩
  rwa [he] at hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem isPathConnected_ne_zero_of_analytic_convex {V : Set E} (ho : IsOpen V)
    (hc : Convex ℝ V) {f : E → F} (hf : AnalyticOnNhd ℂ f V)
    (hn : ∃ z ∈ V, f z ≠ 0) : IsPathConnected {z ∈ V | f z ≠ 0} := by
  rw [isPathConnected_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hne⟩ := hn
    exact ⟨z, hz, hne⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  let l := AffineMap.lineMap (k := ℂ) x y
  have hl : AnalyticOnNhd ℂ l univ := by
    intro z _
    change AnalyticAt ℂ (fun t : ℂ ↦ t • (y - x) + x) z
    fun_prop
  have hcl : Continuous l := continuous_iff_continuousAt.mpr fun z ↦
    (hl z (mem_univ _)).continuousAt
  have hv : Convex ℝ (l ⁻¹' V) := by
    intro a ha b hb s t hs ht hst
    have he : l (s • a + t • b) = s • l a + t • l b := by
      simp only [l, AffineMap.lineMap_apply_module', add_smul, smul_add, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hst, one_smul]
    rw [mem_preimage, he]
    exact hc ha hb hs ht hst
  have h0 : l 0 = x := by simp [l]
  have h1 : l 1 = y := by simp [l]
  have h0' : (0 : ℂ) ∈ l ⁻¹' V := by simpa [l]
  have h1' : (1 : ℂ) ∈ l ⁻¹' V := by simpa [l]
  have ha : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' V) :=
    AnalyticOnNhd.comp hf (hl.mono (subset_univ _)) (fun _ h ↦ h)
  have hn0 : (f ∘ l) 0 ≠ 0 := by simpa [h0]
  have hn1 : (f ∘ l) 1 ≠ 0 := by simpa [h1]
  have hp := isPathConnected_ne_zero_of_analytic_line (ho.preimage hcl)
    ⟨⟨0, h0'⟩, hv.isPreconnected⟩ ha ⟨0, h0', hn0⟩
  have hj := (hp.joinedIn 0 ⟨h0', hn0⟩ 1 ⟨h1', hn1⟩).map hcl.continuousOn
  rw [h0, h1] at hj
  exact hj.mono (by rintro _ ⟨z, hz, rfl⟩; exact hz)

/-- A nontrivial local analytic equation near a point gives arbitrarily
small open neighborhoods with path-connected complement of its zeros. -/
theorem exists_pathConnected_trace_analytic [CompleteSpace F] {X : Type*} [TopologicalSpace X]
    {U : Set X} {x : X} (e : OpenPartialHomeomorph X E) (he : x ∈ e.source)
    {f : E → F} (hf : AnalyticAt ℂ f (e x)) (hn : ¬ f =ᶠ[𝓝 (e x)] 0)
    (hu : ∀ᶠ y in 𝓝 x, y ∈ U ↔ f (e y) ≠ 0)
    {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      IsPathConnected ((Subtype.val : U → X) ⁻¹' W) := by
  have het := e.map_source he
  have hs : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.continuousAt_symm het).tendsto
  have ht : ∀ᶠ t in 𝓝 (e x), t ∈ e.target ∧ AnalyticAt ℂ f t ∧
      e.symm t ∈ V ∧ (e.symm t ∈ U ↔ f t ≠ 0) := by
    filter_upwards [e.open_target.mem_nhds het, hf.eventually_analyticAt, hs hv,
      hs.eventually hu] with t hte ha hV hU
    exact ⟨hte, ha, hV, by simpa only [e.right_inv hte] using hU⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ht
  let B := ball (e x) r
  have hn' : ∃ t ∈ B, f t ≠ 0 := by
    by_contra! h
    exact hn (Filter.eventuallyEq_of_mem (ball_mem_nhds (e x) hr) h)
  have hc := isPathConnected_ne_zero_of_analytic_convex (V := B) (f := f)
    isOpen_ball (convex_ball _ _) (fun _ h ↦ (hb h).2.1) hn'
  let W := e.source ∩ e ⁻¹' B
  have hw : W ⊆ V := by
    intro y hy
    simpa only [e.left_inv hy.1] using (hb hy.2).2.2.1
  refine ⟨W, e.isOpen_inter_preimage isOpen_ball, ⟨he, mem_ball_self hr⟩, hw, ?_⟩
  rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_val]
  have heq : U ∩ W = e.symm '' {t ∈ B | f t ≠ 0} := by
    ext y
    constructor
    · rintro ⟨hy, hys, hyb⟩
      exact ⟨e y, ⟨hyb, (hb hyb).2.2.2.mp (by simpa only [e.left_inv hys])⟩, e.left_inv hys⟩
    · rintro ⟨t, ⟨htb, htn⟩, rfl⟩
      have ht' := (hb htb).1
      exact ⟨(hb htb).2.2.2.mpr htn, e.map_target ht',
        show e (e.symm t) ∈ B by rwa [e.right_inv ht']⟩
  rw [heq]
  exact hc.image' (e.continuousOn_symm.mono fun _ h ↦ (hb h.1).1)

end ComplexGeometry
