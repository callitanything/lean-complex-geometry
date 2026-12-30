/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/- `frame_cut` is adapted from `AtiyahSinger/Analysis/GlobalDifferentialOperator.lean`,
lines 681--723, Lean-Atiyah-Singer commit 687bb244144ef6153199ae953fc63610221267e4.
It applies the same cutoff simultaneously to all basis vectors. -/
module

public import ComplexGeometryHRR.ScalarFirstJet
public import ComplexGeometryHRR.CoordinateFirst
public import AtiyahSinger.Analysis.GlobalDifferentialOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
open AtiyahSinger Bundle Filter
open scoped ContDiff Manifold Topology

namespace IndexInterop

abbrev RealSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Model (r : ℕ) := EuclideanSpace ℂ (Fin r)

def scalars (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (RealSpace n) M] :
    Submodule ℂ (M → ℂ) where
  carrier := {u | ContMDiff 𝓘(ℝ, RealSpace n) 𝓘(ℝ, ℂ) ∞ u}
  zero_mem' := contMDiff_const
  add_mem' hu hv := ContMDiff.add hu hv
  smul_mem' c u hu := ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contMDiff.comp
    (show ContMDiff 𝓘(ℝ, RealSpace n) 𝓘(ℝ, ℂ) ∞ u from hu)

variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (RealSpace n) M]
  (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (Model r) E)] [FiberBundle (Model r) E] [VectorBundle ℂ (Model r) E]
  (F : M → Type*) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)]
  [TopologicalSpace (TotalSpace (Model q) F)] [FiberBundle (Model q) F] [VectorBundle ℂ (Model q) F]

local notation "I" => 𝓘(ℝ, RealSpace n)
local notation "Z" => 𝓘(ℝ, ℂ)
local notation "Sec" => smoothSections (n := n) (r := r) E
local notation "Out" => smoothSections (n := n) (r := q) F

def unitFunction : scalars n M :=
  ⟨fun _ ↦ 1, contMDiff_const⟩

/-- A smooth scalar acts in the given frame by ordinary multiplication. -/
def action (s : Sec) : scalars n M →ₗ[ℂ] Sec where
  toFun u := ⟨fun y ↦ u.val y • s.val y, by
    intro e he
    let := he
    have hu : ContMDiff I Z ∞ u.val := u.property
    have hmul : ContDiff ℝ ∞ (fun z : ℂ × Model r ↦ z.1 • z.2) := contDiff_smul
    apply (hmul.contMDiff.comp_contMDiffOn
      (hu.contMDiffOn.prodMk_space (s.property e he))).congr
    intro y hy
    exact (e.linearEquivAt ℂ y hy).map_smul _ _⟩
  map_add' u v := by
    apply Subtype.ext
    funext y
    exact add_smul (u.val y) (v.val y) (s.val y)
  map_smul' z u := by
    apply Subtype.ext
    funext y
    exact mul_smul z (u.val y) (s.val y)

theorem unit_action (s : Sec) : action E s unitFunction = s := by
  apply Subtype.ext
  funext y
  exact one_smul ℂ (s.val y)

def evalCoord (f : Trivialization (Model q) (π (Model q) F)) [MemTrivializationAtlas f]
    (y : M) (hy : y ∈ f.baseSet) : Out →ₗ[ℂ] Model q where
  toFun t := (f ⟨y, t.val y⟩).2
  map_add' s t := (f.linearEquivAt ℂ y hy).map_add (s.val y) (t.val y)
  map_smul' z s := (f.linearEquivAt ℂ y hy).map_smul z (s.val y)

def KillsZeroJet (P : Sec →ₗ[ℂ] Out) : Prop :=
  ∀ (c : OpenPartialHomeomorph M (RealSpace n)), c ∈ atlas (RealSpace n) M →
    ∀ y ∈ c.source, ∀ u : scalars n M, u.val y = 0 → fderiv ℝ (u.val ∘ c.symm) (c y) = 0 →
      ∀ s : Sec, (P (action E s u)).val y = 0

variable [T2Space M] [IsManifold 𝓘(ℝ, RealSpace n) ∞ M]

theorem scalar_cut {x : M} (b : SmoothBumpFunction I x) {U : Set M}
    (hU : IsOpen U) (hb : tsupport b ⊆ U) (u : M → ℂ) (hu : ContMDiffOn I Z ∞ u U) :
    ∃ s : scalars n M, ∀ y, b y = 1 → s.val y = u y := by
  refine ⟨⟨fun y ↦ b y • u y, ?_⟩, fun y hy ↦ ?_⟩
  · change ContMDiff I Z ∞ (fun y ↦ b y • u y)
    apply contMDiff_of_tsupport
    intro y hy
    have hyU := hb (tsupport_smul_subset_left _ _ hy)
    exact b.contMDiffAt.smul ((hu y hyU).contMDiffAt (hU.mem_nhds hyU))
  · change b y • u y = u y
    rw [hy, one_smul]

section Frame
variable [IsSmoothComplexBundle (n := n) (r := r) E]

/-- A frame vector extended by a bump with support in the given trivialization. -/
theorem frame_cut (e : Trivialization (Model r) (π (Model r) E)) [MemTrivializationAtlas e]
    {x : M} (b : SmoothBumpFunction I x) (hb : tsupport b ⊆ e.baseSet) (a : Model r) :
    ∃ s : Sec, ∀ y ∈ e.baseSet, b y = 1 → (e ⟨y, s.val y⟩).2 = a := by
  let v : ∀ y, E y := fun y ↦ (b y : ℂ) • e.symmL ℂ y a
  refine ⟨⟨v, ?_⟩, ?_⟩
  · intro f hf y hy
    let := hf
    by_cases hyb : y ∈ tsupport b
    · have hye := hb hyb
      have htransition :=
        (IsSmoothComplexBundle.contMDiffOn_coordChange (n := n) e f).contMDiffAt
          ((e.open_baseSet.inter f.open_baseSet).mem_nhds ⟨hye, hy⟩)
      have happly : ContDiff ℝ ∞ (fun L : Model r →L[ℂ] Model r ↦ L a) :=
        (show ContDiff ℂ ∞ _ from contDiff_id.clm_apply contDiff_const).restrict_scalars ℝ
      have hcoord := happly.comp_contMDiffAt htransition
      have hscalar := Complex.ofRealCLM.contMDiff.comp b.contMDiff
      have hmul : ContDiff ℝ ∞ (fun p : ℂ × Model r ↦ p.1 • p.2) := contDiff_smul
      have hlocal := hmul.comp_contMDiffAt (hscalar.contMDiffAt.prodMk_space hcoord)
      apply (hlocal.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [e.open_baseSet.mem_nhds hye, f.open_baseSet.mem_nhds hy] with z hze hzf
      change (f.linearEquivAt ℂ z hzf) ((b z : ℂ) • e.symmL ℂ z a) =
        (b z : ℂ) • e.coordChangeL ℂ f z a
      rw [map_smul, e.coordChangeL_apply f ⟨hze, hzf⟩, e.symmL_apply hze]
      rfl
    · apply (contMDiffAt_const (c := (0 : Model r)) |>.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [((isClosed_tsupport b).isOpen_compl.mem_nhds hyb),
        f.open_baseSet.mem_nhds hy] with z hzb hzf
      change (f.linearEquivAt ℂ z hzf) ((b z : ℂ) • e.symmL ℂ z a) = 0
      rw [image_eq_zero_of_notMem_tsupport hzb, Complex.ofReal_zero, zero_smul, map_zero]
  · intro y hy hyb
    change (e.linearEquivAt ℂ y hy) ((b y : ℂ) • e.symmL ℂ y a) = a
    rw [hyb, Complex.ofReal_one, one_smul, e.symmL_apply hy]
    exact (e.linearEquivAt ℂ y hy).apply_symm_apply a

omit [IsSmoothComplexBundle (n := n) (r := r) E] in
/-- A section vanishing locally is the product of itself with a global scalar
which is zero on a smaller neighborhood. -/
theorem map_germ (P : Sec →ₗ[ℂ] Out) (hP : KillsZeroJet E F P)
    (c : OpenPartialHomeomorph M (RealSpace n)) (hc : c ∈ atlas (RealSpace n) M)
    {y : M} (hy : y ∈ c.source) {s t : Sec} (h : ∀ᶠ z in 𝓝 y, s.val z = t.val z) :
    (P s).val y = (P t).val y := by
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport («I» := I) y).mem_iff.mp h
  let u : scalars n M := ⟨fun z ↦ 1 - (b z : ℂ),
    contMDiff_const.sub (Complex.ofRealCLM.contMDiff.comp b.contMDiff)⟩
  have he : u.val ∘ c.symm =ᶠ[𝓝 (c y)] (fun _ ↦ 0) := by
    have ht : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa only [c.left_inv hy] using (c.symm.continuousAt (c.map_source hy)).tendsto
    filter_upwards [ht.eventually b.eventuallyEq_one] with z hz
    change 1 - (b (c.symm z) : ℂ) = 0
    rw [show b (c.symm z) = 1 from hz, Complex.ofReal_one, sub_self]
  have hz := hP c hc y hy u (by change 1 - (b y : ℂ) = 0; simp)
    (by rw [he.fderiv_eq]; simp) (s - t)
  have hu : action E (s - t) u = s - t := by
    apply Subtype.ext
    funext z
    change (1 - (b z : ℂ)) • (s.val z - t.val z) = s.val z - t.val z
    by_cases hzb : z ∈ tsupport b
    · rw [show s.val z = t.val z from hb hzb, sub_self, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hzb, Complex.ofReal_zero, sub_zero, one_smul]
  rw [hu, map_sub] at hz
  exact sub_eq_zero.mp hz

/-- The same cutoff works for all the model frame vectors, coordinates and
components of every smooth section. -/
theorem local_data (c : OpenPartialHomeomorph M (RealSpace n))
    (hc : c ∈ atlas (RealSpace n) M)
    (e : Trivialization (Model r) (π (Model r) E)) [MemTrivializationAtlas e]
    {W : Set M} (hW : IsOpen W) (hw : W ⊆ c.source ∩ e.baseSet)
    (x : M) (hx : x ∈ W) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      ∃ (v : Fin r → Sec) (t : Fin n → scalars n M),
        (∀ y ∈ U, ∀ j, (t j).val y = ((c y) j : ℂ)) ∧
        ∀ s : Sec, ∃ w : Fin r → scalars n M,
          (∀ y ∈ U, ∀ k, (w k).val y = (e ⟨y, s.val y⟩).2 k) ∧
          ∀ y ∈ U, s.val y = (∑ k, action E (v k) (w k)).val y := by
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport («I» := I) x).mem_iff.mp
    (hW.mem_nhds hx)
  obtain ⟨U, hU, ho, hxu⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hx) b.eventuallyEq_one)
  have h1 {y} (hy : y ∈ U) : b y = 1 := (hU hy).2
  have hbe : tsupport b ⊆ e.baseSet := fun _ hy ↦ (hw (hb hy)).2
  have hbc : tsupport b ⊆ c.source := fun _ hy ↦ (hw (hb hy)).1
  choose v hv using fun k : Fin r ↦ frame_cut E e b hbe (EuclideanSpace.single k 1)
  have hcc := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas («I» := I) (n := ∞) hc)
  have hcp (j : Fin n) : ContMDiffOn I Z ∞ (fun y ↦ ((c y) j : ℂ)) c.source :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j).contMDiff.comp_contMDiffOn hcc)
  choose t ht using fun j ↦ scalar_cut b c.open_source hbc _ (hcp j)
  refine ⟨U, ho, hxu, fun _ hy ↦ (hU hy).1, v, t, fun y hy j ↦ ht j y (h1 hy), ?_⟩
  intro s
  have hsp (k : Fin r) : ContMDiffOn I Z ∞ (fun y ↦ (e ⟨y, s.val y⟩).2 k) e.baseSet :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r ↦ ℂ) k).contMDiff.comp_contMDiffOn
      (s.property e inferInstance)
  choose w hws using fun k ↦ scalar_cut b e.open_baseSet hbe _ (hsp k)
  refine ⟨w, fun y hy k ↦ hws k y (h1 hy), ?_⟩
  intro y hy
  have hye := (hw (hU hy).1).2
  let L := e.linearEquivAt ℂ y hye
  have hv' (k : Fin r) : L ((v k).val y) = EuclideanSpace.single k 1 := hv k y hye (h1 hy)
  have hs' (k : Fin r) : (w k).val y = L (s.val y) k := hws k y (h1 hy)
  apply L.injective
  rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
  change L (s.val y) = ∑ k, L ((w k).val y • (v k).val y)
  simp only [map_smul, hv', hs']
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin r) ℂ).sum_repr (L (s.val y))).symm

end Frame

section Coordinates
omit [T2Space M]

/-- Section coordinates are smooth wherever both choices are defined. -/
theorem section_smooth (c : OpenPartialHomeomorph M (RealSpace n))
    (hc : c ∈ atlas (RealSpace n) M)
    (f : Trivialization (Model q) (π (Model q) F)) [MemTrivializationAtlas f]
    (t : Out) (y : M) (hy : y ∈ c.source) (hf : y ∈ f.baseSet) :
    ContDiffAt ℝ ∞ (sectionInChart F c f t.val) (c y) := by
  have hs := (t.property f inferInstance).contMDiffAt (f.open_baseSet.mem_nhds hf)
  have hsym := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas («I» := I) (n := ∞) hc) (c.map_source hy)
  rw [← contMDiffAt_iff_contDiffAt]
  have ht : ContMDiffAt I 𝓘(ℝ, Model q) ∞
      (fun z ↦ (f ⟨z, t.val z⟩).2) (c.symm (c y)) := by rw [c.left_inv hy]; exact hs
  exact ht.comp (c y) hsym

theorem section_smoothOn (c : OpenPartialHomeomorph M (RealSpace n))
    (hc : c ∈ atlas (RealSpace n) M)
    (f : Trivialization (Model q) (π (Model q) F)) [MemTrivializationAtlas f]
    {U : Set M} (hU : U ⊆ c.source ∩ f.baseSet) (t : Out) :
    ContDiffOn ℝ ∞ (sectionInChart F c f t.val) (c '' U) := by
  rintro _ ⟨y, hy, rfl⟩
  exact (section_smooth F c hc f t y (hU hy).1 (hU hy).2).contDiffWithinAt

theorem derivative_component (u : RealSpace n → Model r)
    {z : RealSpace n} (h : DifferentiableAt ℝ u z) (k : Fin r)
    (w : RealSpace n → ℂ) (hw : w =ᶠ[𝓝 z] (fun x ↦ u x k)) :
    DifferentiableAt ℝ w z ∧
      ∀ v, fderiv ℝ w z v = fderiv ℝ u z v k := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r ↦ ℂ) k
  have hc : HasFDerivAt w (L.comp (fderiv ℝ u z)) z :=
    (L.hasFDerivAt.comp z h.hasFDerivAt).congr_of_eventuallyEq hw
  exact ⟨hc.differentiableAt, fun v ↦ by rw [hc.fderiv]; rfl⟩

omit [IsManifold 𝓘(ℝ, RealSpace n) ∞ M] in
theorem action_rule (P : Sec →ₗ[ℂ] Out) (hP : KillsZeroJet E F P)
    (c : OpenPartialHomeomorph M (RealSpace n)) (hc : c ∈ atlas (RealSpace n) M)
    (f : Trivialization (Model q) (π (Model q) F)) [MemTrivializationAtlas f]
    {y : M} (hy : y ∈ c.source) (hf : y ∈ f.baseSet)
    (t : Fin n → scalars n M)
    (ht : ∀ᶠ z in 𝓝 (c y), ∀ j, (t j).val (c.symm z) = (z j : ℂ))
    (v : Sec) (w : scalars n M) (hw : DifferentiableAt ℝ (w.val ∘ c.symm) (c y)) :
    evalCoord F f y hf (P (action E v w)) =
      w.val y • sectionInChart F c f (P v).val (c y) +
      ∑ j, fderiv ℝ (w.val ∘ c.symm) (c y) (EuclideanSpace.single j 1) •
        (sectionInChart F c f (P (action E v (t j))).val (c y) -
          ((c y) j : ℂ) • sectionInChart F c f (P v).val (c y)) := by
  let D := (evalCoord F f y hf).comp (P.comp (action E v))
  have kill (u : scalars n M) (hu : u.val (c.symm (c y)) = 0)
      (hd : fderiv ℝ (u.val ∘ c.symm) (c y) = 0) : D u = 0 := by
    rw [c.left_inv hy] at hu
    change (f.linearEquivAt ℂ y hf) ((P (action E v u)).val y) = 0
    rw [hP c hc y hy u hu hd v, map_zero]
  have he := scalar_rule (scalars n M) D w unitFunction (fun _ ↦ rfl) t (c y) c.symm ht hw kill
  have coord (s : Out) : sectionInChart F c f s.val (c y) = evalCoord F f y hf s := by
    unfold sectionInChart
    rw [c.left_inv hy]
    rfl
  simp only [D, LinearMap.comp_apply, unit_action, c.left_inv hy] at he
  simp only [coord]
  exact he

end Coordinates

theorem expression_at (P : Sec →ₗ[ℂ] Out) (hP : KillsZeroJet E F P)
    (c : OpenPartialHomeomorph M (RealSpace n)) (hc : c ∈ atlas (RealSpace n) M)
    (e : Trivialization (Model r) (π (Model r) E)) [MemTrivializationAtlas e]
    (f : Trivialization (Model q) (π (Model q) F)) [MemTrivializationAtlas f]
    {y : M} (hy : y ∈ c.source) (he : y ∈ e.baseSet) (hf : y ∈ f.baseSet)
    (v : Fin r → Sec) (t : Fin n → scalars n M) (s : Sec) (w : Fin r → scalars n M)
    (ht : ∀ᶠ z in 𝓝 y, ∀ j, (t j).val z = ((c z) j : ℂ))
    (hw : ∀ᶠ z in 𝓝 y, ∀ k, (w k).val z = (e ⟨z, s.val z⟩).2 k)
    (hv : ∀ᶠ z in 𝓝 y, s.val z = (∑ k, action E (v k) (w k)).val z) :
    let u := sectionInChart E c e s.val
    (f ⟨y, (P s).val y⟩).2 =
      (∑ k, u (c y) k • sectionInChart F c f (P (v k)).val (c y)) +
        ∑ j, ∑ k, fderiv ℝ u (c y) (EuclideanSpace.single j 1) k •
          (sectionInChart F c f (P (action E (v k) (t j))).val (c y) -
            ((c y) j : ℂ) • sectionInChart F c f (P (v k)).val (c y)) := by
  intro u
  have hu : DifferentiableAt ℝ u (c y) :=
    (section_smooth E c hc e s y hy he).differentiableAt (by simp)
  have hcsy : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [c.left_inv hy] using (c.symm.continuousAt (c.map_source hy)).tendsto
  have hct : ∀ᶠ z in 𝓝 (c y), ∀ j, (t j).val (c.symm z) = (z j : ℂ) := by
    filter_upwards [hcsy.eventually ht, c.open_target.mem_nhds (c.map_source hy)] with z hz htz j
    rw [hz j, c.right_inv htz]
  have step (k : Fin r) : evalCoord F f y hf (P (action E (v k) (w k))) =
      u (c y) k • sectionInChart F c f (P (v k)).val (c y) +
        ∑ j, fderiv ℝ u (c y) (EuclideanSpace.single j 1) k •
          (sectionInChart F c f (P (action E (v k) (t j))).val (c y) -
            ((c y) j : ℂ) • sectionInChart F c f (P (v k)).val (c y)) := by
    have hcomp : (w k).val ∘ c.symm =ᶠ[𝓝 (c y)] (fun z ↦ u z k) :=
      (hcsy.eventually hw).mono fun z hz ↦ hz k
    have hval : (w k).val y = u (c y) k := by
      simpa only [Function.comp_apply, c.left_inv hy] using hcomp.eq_of_nhds
    obtain ⟨hd, hderiv⟩ := derivative_component u hu k _ hcomp
    rw [action_rule E F P hP c hc f hy hf t hct (v k) (w k) hd]
    simp only [hval, hderiv]
  have hlocal : evalCoord F f y hf (P s) =
      evalCoord F f y hf (P (∑ k, action E (v k) (w k))) :=
    congrArg (f.linearEquivAt ℂ y hf) (map_germ E F P hP c hc hy hv)
  refine hlocal.trans ?_
  simp only [map_sum, step, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin r)) (t := Finset.univ (α := Fin n))]

/-- Only first jets of scalar multiples are needed to obtain an order-one
expression for all independent choices of base chart and trivializations. -/
theorem differential_of_jet [IsSmoothComplexBundle (n := n) (r := r) E]
    (P : Sec →ₗ[ℂ] Out) (hP : KillsZeroJet E F P) : IsDifferentialOperator E F 1 P := by
  intro c hc e he f hf x hx
  obtain ⟨U, ho, hu, hU, v, t, ht, hv⟩ := local_data E c hc e
    ((c.open_source.inter e.open_baseSet).inter f.open_baseSet) (fun _ h ↦ h.1) x hx
  have hcf : U ⊆ c.source ∩ f.baseSet := fun _ h ↦ ⟨(hU h).1.1, (hU h).2⟩
  let B : Fin r → RealSpace n → Model q := fun k ↦ sectionInChart F c f (P (v k)).val
  let A : Fin n → Fin r → RealSpace n → Model q := fun j k z ↦
    sectionInChart F c f (P (action E (v k) (t j))).val z - (z j : ℂ) • B k z
  have hb (k : Fin r) : ContDiffOn ℝ ∞ (B k) (c '' U) :=
    section_smoothOn F c hc f hcf _
  have ha (j : Fin n) (k : Fin r) : ContDiffOn ℝ ∞ (A j k) (c '' U) := by
    have hj : ContDiff ℝ ∞ (fun z : RealSpace n ↦ (z j : ℂ)) :=
      (Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j)).contDiff
    have hmul : ContDiff ℝ ∞ (fun z : ℂ × Model q ↦ z.1 • z.2) := contDiff_smul
    exact (section_smoothOn F c hc f hcf (P (action E (v k) (t j)))).sub
      (hmul.comp_contDiffOn (hj.contDiffOn.prodMk (hb k)))
  obtain ⟨Q, hQ⟩ := expression_from_columns B A hb ha
  refine ⟨U, ho, hu, Q, hU, ?_⟩
  intro s y hy
  obtain ⟨w, hw, hws⟩ := hv s
  rw [hQ]
  have hh := ho.mem_nhds hy
  exact expression_at E F P hP c hc e f (hU hy).1.1 (hU hy).1.2 (hU hy).2
    v t s w (eventually_of_mem hh ht) (eventually_of_mem hh hw) (eventually_of_mem hh hws)


end IndexInterop
