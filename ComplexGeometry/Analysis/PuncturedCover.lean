module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small lifts for a covering by punctured space

For a covering of a compact Hausdorff space by a punctured finite-dimensional
vector space, there is a fixed open ball in the cover whose projection lifts
arbitrarily close to the puncture. This requires no regularity of the covering
in the sense of deck transformations.
-/

public section

open Function Metric Set Filter
open scoped Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [CompactSpace M] [T2Space M] {π : E → M}

theorem exists_small_lifts_of_punctured_cover
    (h : IsCoveringMap (fun x : {z : E // z ≠ 0} ↦ π x.val))
    (hs : SurjOn π {0}ᶜ univ) :
    ∃ w : E, ∃ r : ℝ, 0 < r ∧ ball w r ⊆ {0}ᶜ ∧
      ∀ ε : ℝ, 0 < ε → ∃ A : E → E, ContinuousOn A (ball w r) ∧
        MapsTo A (ball w r) (ball 0 ε ∩ {0}ᶜ) ∧ EqOn (π ∘ A) π (ball w r) := by
  classical
  let Q : Set E := {0}ᶜ
  let f : Q → M := fun x ↦ π x.val
  have hπ : ContinuousOn π Q := continuousOn_iff_continuous_domRestrict.mpr h.continuous
  have : NeBot (𝓝[≠] (0 : E)) := Module.punctured_nhds_neBot ℝ E 0
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (Filter.map π (𝓝[≠] (0 : E)))
  obtain ⟨w, hwQ, hw⟩ := hs (mem_univ p)
  obtain ⟨hdisc, U, hpU, hU, -, H, hH⟩ := h p
  have hVopen : IsOpen (Q ∩ π ⁻¹' U) :=
    hπ.isOpen_inter_preimage (isOpen_compl_singleton) hU
  have hwV : w ∈ Q ∩ π ⁻¹' U := ⟨hwQ, by simpa [hw] using hpU⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hwV)
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hclosed : closedBall w r' ⊆ Q ∩ π ⁻¹' U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrsub
  refine ⟨w, r', hr', (ball_subset_closedBall.trans hclosed).trans inter_subset_left, ?_⟩
  intro ε hε
  let K : Set M := π '' closedBall w r'
  have hK : IsCompact K := (isCompact_closedBall w r').image_of_continuousOn
    (hπ.mono (hclosed.trans inter_subset_left))
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hclosed hz).2
  have hsphereQ : sphere (0 : E) ε ⊆ Q := by
    intro z hz
    have hz' : dist z 0 = ε := hz
    have : z ≠ 0 := by
      intro he
      subst z
      simp only [dist_self] at hz'
      linarith
    simpa [Q] using this
  let T₀ : Set E := sphere 0 ε ∩ π ⁻¹' K
  have hT₀ : IsCompact T₀ := by
    apply (isCompact_sphere (0 : E) ε).of_isClosed_subset
    · exact (hπ.mono hsphereQ).preimage_isClosed_of_isClosed isClosed_sphere hK.isClosed
    · exact inter_subset_left
  let T : Set Q := Subtype.val ⁻¹' T₀
  have hT : IsCompact T := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hT₀
    rintro z ⟨hz, hzK⟩
    exact ⟨⟨z, hsphereQ hz⟩, rfl⟩
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have : DiscreteTopology (f ⁻¹' {p}) := hdisc
  let label : T → (f ⁻¹' {p}) := fun z ↦
    (H ⟨z.val, hKU z.property.2⟩).2
  have hlabel : Continuous label := by
    apply Continuous.snd
    apply H.continuous.comp
    fun_prop
  let B : Set (f ⁻¹' {p}) := range label
  have hB : B.Finite := (isCompact_range hlabel).finite_of_discrete
  let KU : Set U := Subtype.val ⁻¹' K
  have hKUcompact : IsCompact KU := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    intro z hz
    exact ⟨⟨z, hKU hz⟩, rfl⟩
  let F : U × (f ⁻¹' {p}) → E := fun a ↦ (H.symm a).val.val
  have hF : Continuous F := continuous_subtypeVal.comp (continuous_subtypeVal.comp H.symm.continuous)
  let C : Set E := F '' (KU ×ˢ B)
  have hC : IsCompact C := (hKUcompact.prod hB.isCompact).image hF
  have hCzero : (0 : E) ∉ C := by
    rintro ⟨a, ha, he⟩
    have hn := (H.symm a).val.property
    exact hn he
  have hCopen : IsOpen Cᶜ := hC.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hδC⟩ := Metric.mem_nhds_iff.mp (hCopen.mem_nhds hCzero)
  let W : Set M := π '' ball w r'
  have hWopen : IsOpen W := by
    have ho := h.isOpenMap (Subtype.val ⁻¹' ball w r')
      (isOpen_ball.preimage continuous_subtypeVal)
    convert ho using 1
    ext y
    simp only [W, mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, (hclosed (ball_subset_closedBall hz)).1⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
  have hpW : p ∈ W := ⟨w, mem_ball_self hr', hw⟩
  have hfreq := hp.frequently (hWopen.mem_nhds hpW)
  rw [frequently_map] at hfreq
  have hnear : ball (0 : E) (min δ ε) ∩ Q ∈ 𝓝[≠] (0 : E) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (lt_min hδ hε)))
      self_mem_nhdsWithin
  obtain ⟨z, hzW, hzsmall, hzQ⟩ := (hfreq.and_eventually hnear).exists
  obtain ⟨v, hvball, hvπ⟩ := hzW
  have hzK : π z ∈ K := ⟨v, ball_subset_closedBall hvball, hvπ⟩
  let zz : Q := ⟨z, hzQ⟩
  let i : f ⁻¹' {p} := (H ⟨zz, hKU hzK⟩).2
  have hi : i ∉ B := by
    intro hiB
    have hCz : z ∈ C := by
      refine ⟨(⟨π z, hKU hzK⟩, i), ⟨hzK, hiB⟩, ?_⟩
      change (H.symm (⟨π z, hKU hzK⟩, i)).val.val = z
      have he : (⟨π z, hKU hzK⟩, i) = H ⟨zz, hKU hzK⟩ := by
        apply Prod.ext
        · apply Subtype.ext
          exact (hH ⟨zz, hKU hzK⟩).symm
        · rfl
      exact (congrArg F he).trans (by simp [F, zz])
    exact hδC (ball_subset_ball (min_le_left _ _) hzsmall) hCz
  let D : Set E := ball w r'
  have hDQ : D ⊆ Q := (ball_subset_closedBall.trans hclosed).trans inter_subset_left
  have hDU : ∀ x ∈ D, π x ∈ U := fun x hx ↦ (hclosed (ball_subset_closedBall hx)).2
  let b : D → U := fun x ↦ ⟨π x.val, hDU x.val x.property⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact (hπ.mono hDQ).domRestrict
  let a : D → E := fun x ↦ F (b x, i)
  have ha : Continuous a := hF.comp (hb.prodMk continuous_const)
  let A : E → E := fun x ↦ if hx : x ∈ D then a ⟨x, hx⟩ else 0
  have hA (x : E) (hx : x ∈ D) : A x = a ⟨x, hx⟩ := by simp [A, hx]
  have hAcont : ContinuousOn A D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : D.domRestrict A = a := funext fun x ↦ hA x.val x.property
    rw [he]; exact ha
  have hproj (x : D) : π (a x) = π x.val := by
    have he := hH (H.symm (b x, i))
    rw [H.apply_symm_apply] at he
    exact he.symm
  have hne (x : D) : a x ≠ 0 := (H.symm (b x, i)).val.property
  have hav : a ⟨v, hvball⟩ = z := by
    have he : (b ⟨v, hvball⟩, i) = H ⟨zz, hKU hzK⟩ := by
      apply Prod.ext
      · apply Subtype.ext
        change π v = _
        exact hvπ.trans (hH ⟨zz, hKU hzK⟩).symm
      · rfl
    exact (congrArg F he).trans (by simp [F, zz])
  have hboundary (x : D) : a x ∉ sphere (0 : E) ε := by
    intro hx
    have hxK : π (a x) ∈ K := by
      rw [hproj x]
      exact ⟨x.val, ball_subset_closedBall x.property, rfl⟩
    let t : T := ⟨⟨a x, hne x⟩, hx, hxK⟩
    have ht : label t = i := by
      change (H ⟨⟨a x, hne x⟩, hKU hxK⟩).2 = i
      have he : (⟨⟨a x, hne x⟩, hKU hxK⟩ : f ⁻¹' U) = H.symm (b x, i) := by
        apply Subtype.ext
        apply Subtype.ext
        rfl
      have hl := congrArg Prod.snd (H.apply_symm_apply (b x, i))
      exact (congrArg (fun z ↦ (H z).2) he).trans hl
    exact hi ⟨t, ht⟩
  have hsmall (x : D) : a x ∈ ball (0 : E) ε := by
    by_contra hx
    have hvsmall : ‖A v‖ < ε := by
      rw [hA v hvball, hav]
      simpa only [mem_ball, dist_zero_right] using
        (ball_subset_ball (min_le_right δ ε) hzsmall)
    have hxlarge : ε ≤ ‖A x.val‖ := by
      rw [hA x.val x.property]
      simpa only [mem_ball, dist_zero_right, not_lt] using hx
    have hcont : ContinuousOn (fun t ↦ ‖A t‖) D := hAcont.norm
    have hex := isPreconnected_ball.intermediate_value hvball x.property hcont
      (show ε ∈ Set.Icc ‖A v‖ ‖A x.val‖ from ⟨hvsmall.le, hxlarge⟩)
    obtain ⟨u, hu, heu⟩ := hex
    have hball : a ⟨u, hu⟩ ∈ sphere (0 : E) ε := by
      simp only [mem_sphere, dist_zero_right, ← hA u hu, heu]
    exact hboundary ⟨u, hu⟩ hball
  refine ⟨A, hAcont, ?_, ?_⟩
  · intro x hx
    rw [hA x hx]
    exact ⟨hsmall ⟨x, hx⟩, hne ⟨x, hx⟩⟩
  · intro x hx
    change π (A x) = π x
    rw [hA x hx]
    exact hproj ⟨x, hx⟩

end ComplexGeometry
