module

public import ComplexGeometryHRR.ActualCoefficient
public import ANNS.ChapterIII.BundleOpenSections

@[expose] public section

/-!
# Combinations of holomorphic sections with continuous coefficients

A finite combination of holomorphic sections, with coefficients that are continuous on a
parameter space, is a continuous map to the total space of the bundle.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger Bundle TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Topology

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)
  {Z κ : Type*} [TopologicalSpace Z] [Fintype κ] {T : Opens X}

/-- The coordinates of a continuous family of vectors in one frame are continuous. -/
theorem continuousAt_read (k : P.I) {p : Z → X} {q : ∀ z, V (p z)} {z₀ : Z}
    (hk : p z₀ ∈ P.U k) (hp : ContinuousAt p z₀)
    (hq : ContinuousAt (fun z ↦ (⟨p z, q z⟩ : TotalSpace (H r) V)) z₀) :
    ContinuousAt (fun z ↦ P.read k (p z) (q z)) z₀ := by
  have he : ContinuousAt (P.e k) (⟨p z₀, q z₀⟩ : TotalSpace (H r) V) :=
    (P.e k).continuousAt ((P.e k).mem_source.mpr hk)
  refine (continuous_snd.continuousAt.comp
    (ContinuousAt.comp (f := fun z ↦ (⟨p z, q z⟩ : TotalSpace (H r) V)) he hq)).congr ?_
  filter_upwards [hp ((P.U k).isOpen.mem_nhds hk)] with z hz
  exact (P.read_apply hz _).symm

/-- Let `p : Z → X` be continuous at `z₀`, and let `q z` be a vector over `p z` that near `z₀` is
`∑ j, c j z • m j (p z)`, with holomorphic sections `m j` and coefficients `c j` continuous at
`z₀`. Then `z ↦ q z` is continuous at `z₀` as a map to the total space. -/
theorem continuousAt_sum_sections {m : κ → ∀ y : T, V y.val} (hm : ∀ j, P.IsSection T (m j))
    {p : Z → X} {c : κ → Z → ℂ} {q : ∀ z, V (p z)} {z₀ : Z} (hz : p z₀ ∈ T)
    (hp : ContinuousAt p z₀) (hc : ∀ j, ContinuousAt (c j) z₀)
    (hq : ∀ z (h : p z ∈ T), q z = ∑ j, c j z • m j ⟨p z, h⟩) :
    ContinuousAt (fun z ↦ (⟨p z, q z⟩ : TotalSpace (H r) V)) z₀ := by
  obtain ⟨k, hk⟩ := P.cover (p z₀)
  have hr (j : κ) : ContinuousAt
      (fun z ↦ P.read k (p z) (HolBundle.Presentation.extend (m j) (p z))) z₀ :=
    ContinuousAt.comp (f := p)
      ((P.good_iff hk).mp ((P.section_iff (m j)).mp (hm j) (p z₀) hz)).continuousAt hp
  have hs : ContinuousAt (fun z ↦ ∑ j, c j z •
      P.read k (p z) (HolBundle.Presentation.extend (m j) (p z))) z₀ :=
    tendsto_finsetSum _ fun j _ ↦ (hc j).smul (hr j)
  have ht := ((P.e k).continuousOn_invFun.continuousAt
    ((P.e k).open_target.mem_nhds ((P.e k).mem_target.mpr
      (show (p z₀, ∑ j, c j z₀ •
        P.read k (p z₀) (HolBundle.Presentation.extend (m j) (p z₀))).1 ∈ _ from hk)))).comp
          (f := fun z ↦ (p z, ∑ j, c j z •
            P.read k (p z) (HolBundle.Presentation.extend (m j) (p z)))) (hp.prodMk hs)
  refine ht.congr ?_
  filter_upwards [hp ((T.isOpen.inter (P.U k).isOpen).mem_nhds ⟨hz, hk⟩)] with z h
  have he := (P.e k).symm_apply_mk_proj (x := (⟨p z, q z⟩ : TotalSpace (H r) V))
    ((P.e k).mem_source.mpr h.2)
  refine Eq.trans (congrArg (fun a ↦ (P.e k).toPartialEquiv.symm (p z, a)) ?_) he
  refine Eq.trans ?_ (P.read_apply h.2 _)
  rw [hq z h.1, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  exact congrArg (fun a ↦ c j z • P.read k (p z) a)
    (HolBundle.Presentation.extend_eq (m j) ⟨p z, h.1⟩)

/-- The section of a bundle with constant coordinates in one frame. -/
theorem isSection_write_of_le (k : P.I) (hT : T ≤ P.U k) (c : H r) :
    P.IsSection T (fun y ↦ P.write k y.val c) :=
  P.ev_section ((P.basis k).constantSection hT c)

/-- The constant section over the whole domain of the frame. -/
theorem isSection_write (k : P.I) (c : H r) :
    P.IsSection (P.U k) (fun y ↦ P.write k y.val c) :=
  isSection_write_of_le P k le_rfl c

end IndexInterop
