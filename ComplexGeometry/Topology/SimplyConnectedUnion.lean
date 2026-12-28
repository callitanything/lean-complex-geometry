module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Subpath

/-!
# A two-open-set criterion for simple connectivity
-/

public section

open Set
open scoped Topology

namespace ComplexGeometry

private theorem paths_homotopic_in {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsSimplyConnected S) {x y : X} (p q : Path x y)
    (hp : range p ⊆ S) (hq : range q ⊆ S) : p.Homotopic q := by
  let : SimplyConnectedSpace S := hS
  have hx : x ∈ S := hp ⟨0, p.source⟩
  have hy : y ∈ S := hp ⟨1, p.target⟩
  let p' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    { toFun := fun t ↦ ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := by apply Subtype.ext; exact p.source
      target' := by apply Subtype.ext; exact p.target }
  let q' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    { toFun := fun t ↦ ⟨q t, hq ⟨t, rfl⟩⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := by apply Subtype.ext; exact q.source
      target' := by apply Subtype.ext; exact q.target }
  have h := (SimplyConnectedSpace.paths_homotopic p' q').map
    ⟨Subtype.val, continuous_subtypeVal⟩
  have hp' : p'.map continuous_subtypeVal = p := by ext t; rfl
  have hq' : q'.map continuous_subtypeVal = q := by ext t; rfl
  rwa [hp', hq'] at h

/-- A space covered by two simply connected open sets with path-connected
intersection is simply connected. -/
theorem simplyConnectedSpace_of_open_pair {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hs : IsSimplyConnected U)
    (ht : IsSimplyConnected V) (hi : IsPathConnected (U ∩ V)) (he : U ∪ V = univ) :
    SimplyConnectedSpace X := by
  classical
  obtain ⟨a, haU, haV⟩ := hi.nonempty
  have hcover (x : X) : x ∈ U ∨ x ∈ V := by
    have : x ∈ U ∪ V := he ▸ mem_univ x
    exact this
  let r (x : X) : Path a x :=
    if hx : x ∈ U then (hs.isPathConnected.joinedIn a haU x hx).somePath
    else (ht.isPathConnected.joinedIn a haV x ((hcover x).resolve_left hx)).somePath
  have hrU (x : X) (hx : x ∈ U) : range (r x) ⊆ U := by
    rintro y ⟨t, rfl⟩
    simp [r, hx]
  have hrV (x : X) (hx : x ∈ V) :
      ∃ q : Path a x, range q ⊆ V ∧ (r x).Homotopic q := by
    by_cases hxU : x ∈ U
    · let j := hi.joinedIn a ⟨haU, haV⟩ x ⟨hxU, hx⟩
      let q := j.somePath
      have hqU : range q ⊆ U := by
        rintro y ⟨t, rfl⟩
        exact (j.somePath_mem t).1
      have hqV : range q ⊆ V := by
        rintro y ⟨t, rfl⟩
        exact (j.somePath_mem t).2
      exact ⟨q, hqV, paths_homotopic_in hs (r x) q (hrU x hxU) hqU⟩
    · refine ⟨r x, ?_, Path.Homotopic.refl _⟩
      rintro y ⟨t, rfl⟩
      simp [r, hxU]
  have hrep (S : Set X) (hS : S = U ∨ S = V) (x : X) (hx : x ∈ S) :
      ∃ q : Path a x, range q ⊆ S ∧ (r x).Homotopic q := by
    rcases hS with rfl | rfl
    · exact ⟨r x, hrU x hx, Path.Homotopic.refl _⟩
    · exact hrV x hx
  have hstep (S : Set X) (hS : S = U ∨ S = V) (hsc : IsSimplyConnected S)
      {x y : X} (hx : x ∈ S) (hy : y ∈ S) (p : Path x y) (hp : range p ⊆ S) :
      (r x).trans p |>.Homotopic (r y) := by
    obtain ⟨qx, hqx, hxr⟩ := hrep S hS x hx
    obtain ⟨qy, hqy, hyr⟩ := hrep S hS y hy
    have hq : range (qx.trans p) ⊆ S := by
      rw [Path.trans_range]
      exact union_subset hqx hp
    exact (hxr.hcomp (Path.Homotopic.refl p)).trans
      ((paths_homotopic_in hsc _ _ hq hqy).trans hyr.symm)
  have hall {x y : X} (p : Path x y) : ((r x).trans p).Homotopic (r y) := by
    let P (t : unitInterval) : Prop :=
      (Path.Homotopic.Quotient.mk (r (p 0))).trans (Path.Homotopic.Quotient.mk (p.subpath 0 t)) = Path.Homotopic.Quotient.mk (r (p t))
    have hmove (s t : unitInterval) (S : Set X) (hS : S = U ∨ S = V)
        (hsc : IsSimplyConnected S) (hseg : range (p.subpath s t) ⊆ S) :
        P s → P t := by
      intro hPs
      have hps : p s ∈ S := hseg ⟨0, (p.subpath s t).source⟩
      have hpt : p t ∈ S := hseg ⟨1, (p.subpath s t).target⟩
      have hst := (Path.Homotopic.Quotient.eq).mpr (hstep S hS hsc hps hpt (p.subpath s t) hseg)
      change (Path.Homotopic.Quotient.mk (r (p s))).trans (Path.Homotopic.Quotient.mk (p.subpath s t)) = Path.Homotopic.Quotient.mk (r (p t)) at hst
      change (Path.Homotopic.Quotient.mk (r (p 0))).trans (Path.Homotopic.Quotient.mk (p.subpath 0 s)) = Path.Homotopic.Quotient.mk (r (p s)) at hPs
      change (Path.Homotopic.Quotient.mk (r (p 0))).trans (Path.Homotopic.Quotient.mk (p.subpath 0 t)) = Path.Homotopic.Quotient.mk (r (p t))
      calc
        _ = ((Path.Homotopic.Quotient.mk (r (p 0))).trans (Path.Homotopic.Quotient.mk (p.subpath 0 s))).trans
              (Path.Homotopic.Quotient.mk (p.subpath s t)) := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.mk_subpath_trans_mk_subpath]
        _ = _ := by rw [hPs, hst]
    have hnear (t : unitInterval) : ∀ᶠ s in 𝓝 t, P t ↔ P s := by
      obtain hU | hV := hcover (p t)
      · have hn : p ⁻¹' U ∈ 𝓝 t := p.continuous.continuousAt.preimage_mem_nhds (hu.mem_nhds hU)
        obtain ⟨l, u, htI, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hn
        filter_upwards [hI] with s hs'
        have hseg : range (p.subpath t s) ⊆ U := by
          rw [Path.range_subpath]
          exact image_subset_iff.mpr ((uIcc_subset_Icc htI hs').trans hsub)
        have hseg' : range (p.subpath s t) ⊆ U := by
          rw [Path.range_subpath, uIcc_comm]
          exact image_subset_iff.mpr ((uIcc_subset_Icc htI hs').trans hsub)
        exact ⟨hmove t s U (Or.inl rfl) hs hseg,
          hmove s t U (Or.inl rfl) hs hseg'⟩
      · have hn : p ⁻¹' V ∈ 𝓝 t := p.continuous.continuousAt.preimage_mem_nhds (hv.mem_nhds hV)
        obtain ⟨l, u, htI, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hn
        filter_upwards [hI] with s hs'
        have hseg : range (p.subpath t s) ⊆ V := by
          rw [Path.range_subpath]
          exact image_subset_iff.mpr ((uIcc_subset_Icc htI hs').trans hsub)
        have hseg' : range (p.subpath s t) ⊆ V := by
          rw [Path.range_subpath, uIcc_comm]
          exact image_subset_iff.mpr ((uIcc_subset_Icc htI hs').trans hsub)
        exact ⟨hmove t s V (Or.inr rfl) ht hseg,
          hmove s t V (Or.inr rfl) ht hseg'⟩
    have hPo : IsOpen {t | P t} := isOpen_iff_mem_nhds.mpr fun t ht ↦
      (hnear t).mono fun s hts ↦ hts.mp ht
    have hPc : IsClosed {t | P t} := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hnear t] with s hts hs'
      exact ht (hts.mpr hs')
    have hP0 : P 0 := by simp [P, Path.subpath_self]
    have hPall : {t | P t} = univ := (show IsClopen {t | P t} from ⟨hPc, hPo⟩).eq_univ ⟨0, hP0⟩
    have hP1 : P 1 := by
      have : (1 : unitInterval) ∈ {t | P t} := hPall ▸ mem_univ 1
      exact this
    have hfinal : ((r (p 0)).trans (p.subpath 0 1)).Homotopic (r (p 1)) := by
      apply Path.Homotopic.Quotient.eq.mp
      exact hP1
    have hcast := hfinal.pathCast rfl p.target.symm
    have hleft : ((r (p 0)).trans (p.subpath 0 1)).cast rfl p.target.symm =
        (r x).trans p := by
      apply Path.ext
      funext t
      simp only [Path.cast_coe]
      simp only [Path.trans_apply, Path.subpath_zero_one, Path.cast_coe]
      have hr0 : (r (p 0) : unitInterval → X) = r x :=
        congrArg (fun u : X ↦ (r u : unitInterval → X)) p.source
      split
      · exact congrFun hr0 _
      · rfl
    have hright : (r (p 1)).cast rfl p.target.symm = r y := by
      apply Path.ext
      funext t
      simp only [Path.cast_coe]
      rw [p.target]
    rwa [hleft, hright] at hcast
  have hpc : IsPathConnected (univ : Set X) := by
    rw [← he]
    exact hs.isPathConnected.union ht.isPathConnected hi.nonempty
  let : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr hpc
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance, ?_⟩
  intro x y p q
  apply Path.Homotopic.Quotient.eq.mp
  have hp := Path.Homotopic.Quotient.eq.mpr (hall p)
  have hq := Path.Homotopic.Quotient.eq.mpr (hall q)
  simp only [Path.Homotopic.Quotient.mk_trans] at hp hq
  have heq := hp.trans hq.symm
  have hcancel := congrArg (fun t ↦ (Path.Homotopic.Quotient.mk (r x)).symm.trans t) heq
  simpa [← Path.Homotopic.Quotient.trans_assoc] using hcancel

end ComplexGeometry
