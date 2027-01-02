module

import ComplexGeometry.Analysis.Hypersurface.Path.CodimensionTwo
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Complex.Basic

/-!
# Removing a closed set locally contained in a plane of complex codimension two

The adapted coordinates need not be the preferred charts of the manifold.
Both maps of each coordinate system are required to be holomorphic.
-/

public section

open Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Around each point of the set, two independent holomorphic coordinates vanish
on the set. A smaller closed subset of the coordinate plane is allowed. -/
def HasCodimTwoCharts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ (n : ℕ) (e : OpenPartialHomeomorph M (ℂ × (Fin n → ℂ))) (i : Fin n),
    x ∈ e.source ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ × (Fin n → ℂ)) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℂ, ℂ × (Fin n → ℂ)) 𝓘(ℂ, E) ∞ e.symm e.target ∧
    ∀ y ∈ e.source, y ∈ S → (e y).1 = 0 ∧ (e y).2 i = 0

variable {S U : Set M}

theorem HasCodimTwoCharts.dense_compl (h : HasCodimTwoCharts E S) :
    Dense Sᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n, e, i, hxs, -, -, hplane⟩ := h x (interior_subset hx)
  let V := e '' (e.source ∩ interior S)
  have hVo : IsOpen V := e.isOpen_image_source_inter isOpen_interior
  have hVne : V.Nonempty := ⟨e x, x, ⟨hxs, hx⟩, rfl⟩
  have hd : Dense (({(0 : ℂ)}ᶜ) : Set ℂ) := dense_compl_singleton 0
  have hd' : Dense ((Prod.fst : ℂ × (Fin n → ℂ) → ℂ) ⁻¹' {(0 : ℂ)}ᶜ) :=
    hd.preimage isOpenMap_fst
  obtain ⟨z, hz, hzV⟩ := hd'.exists_mem_open hVo hVne
  obtain ⟨y, ⟨hys, hy⟩, rfl⟩ := hzV
  have heq := (hplane y hys (interior_subset hy)).1
  exact hz (by simpa using heq)

private theorem eqOn_of_dense_compl {T : Set M} (hT : IsOpen T) (hd : Dense Sᶜ)
    {F : Type*} [TopologicalSpace F] [T2Space F] {a b : M → F}
    (ha : ContinuousOn a T) (hb : ContinuousOn b T)
    (hab : EqOn a b (T \ S)) : EqOn a b T := by
  apply hab.of_subset_closure ha hb sdiff_subset
  simpa [Set.sdiff_eq] using hd.open_subset_closure_inter hT

private theorem local_hartogs_extension (h : HasCodimTwoCharts E S)
    (hS : IsClosed S) (hU : IsOpen U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : M → F} (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f (U \ S))
    {x : M} (hx : x ∈ U) :
    ∃ T, IsOpen T ∧ x ∈ T ∧ T ⊆ U ∧
      ∃ g, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ g T ∧ EqOn g f (T \ S) := by
  by_cases hxS : x ∈ S
  · obtain ⟨n, e, i, hxs, he, he', hplane⟩ := h x hxS
    let V := e.target ∩ e.symm ⁻¹' U
    let P : Set (ℂ × (Fin n → ℂ)) := {z | z.1 = 0 ∧ z.2 i = 0}
    let B := e.target ∩ e.symm ⁻¹' (U \ S)
    let T := e.source ∩ U
    have hVo : IsOpen V := e.isOpen_inter_preimage_symm hU
    have hBo : IsOpen B := e.isOpen_inter_preimage_symm (hU.inter hS.isOpen_compl)
    have hTo : IsOpen T := e.open_source.inter hU
    have hmap : MapsTo e.symm (V \ P) (U \ S) := by
      intro z hz
      refine ⟨hz.1.2, ?_⟩
      intro hzS
      have hs := e.map_target hz.1.1
      have heq := hplane (e.symm z) hs hzS
      apply hz.2
      simpa [P, e.right_inv hz.1.1] using heq
    have hfchart : ContMDiffOn 𝓘(ℂ, ℂ × (Fin n → ℂ)) 𝓘(ℂ, F) ∞
        (f ∘ e.symm) (V \ P) :=
      hf.comp (he'.mono (fun _ hz => hz.1.1)) hmap
    have hfd : DifferentiableOn ℂ (f ∘ e.symm) (V \ P) :=
      hfchart.contDiffOn.differentiableOn (by simp)
    obtain ⟨g, hgd, hgf, -⟩ := exists_extension_off_coordinate_plane hVo i hfd
    have hgmd : ContMDiffOn 𝓘(ℂ, ℂ × (Fin n → ℂ)) 𝓘(ℂ, F) ∞ g V :=
      (hgd.analyticOnNhd_of_finiteDimensional hVo).contDiffOn_of_completeSpace.contMDiffOn
    have hbeq : EqOn g (f ∘ e.symm) B := by
      have hd : Dense ((Prod.fst : ℂ × (Fin n → ℂ) → ℂ) ⁻¹' {(0 : ℂ)}ᶜ) :=
        (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_fst
      let D := B ∩ (Prod.fst : ℂ × (Fin n → ℂ) → ℂ) ⁻¹' {(0 : ℂ)}ᶜ
      have hDV : D ⊆ V \ P := by
        intro z hz
        refine ⟨⟨hz.1.1, hz.1.2.1⟩, ?_⟩
        intro hp
        exact hz.2 (by simpa [P] using hp.1)
      have hdb : D ⊆ B := inter_subset_left
      have hclosure : B ⊆ closure D := hd.open_subset_closure_inter hBo
      have hgb : ContinuousOn g B := hgd.continuousOn.mono (fun _ hz => ⟨hz.1, hz.2.1⟩)
      have hfb : ContinuousOn (f ∘ e.symm) B :=
        (hf.comp (he'.mono inter_subset_left) (fun _ hz => hz.2)).continuousOn
      exact (hgf.mono hDV).of_subset_closure hgb hfb hdb hclosure
    refine ⟨T, hTo, ⟨hxs, hx⟩, inter_subset_right, g ∘ e, ?_, ?_⟩
    · exact hgmd.comp (he.mono inter_subset_left) (fun y hy => ⟨e.map_source hy.1, by simpa [e.left_inv hy.1] using hy.2⟩)
    · intro y hy
      have hyB : e y ∈ B := ⟨e.map_source hy.1.1, by simpa [e.left_inv hy.1.1] using ⟨hy.1.2, hy.2⟩⟩
      simpa [Function.comp_def, e.left_inv hy.1.1] using hbeq hyB
  · have hTo : IsOpen (U \ S) := hU.inter hS.isOpen_compl
    refine ⟨U \ S, hTo, ⟨hx, hxS⟩, sdiff_subset, f, hf, ?_⟩
    exact fun _ _ => rfl

/-- Hartogs extension on any open part of the manifold, including uniqueness there. -/
theorem HasCodimTwoCharts.exists_extension (h : HasCodimTwoCharts E S)
    (hS : IsClosed S) (hU : IsOpen U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : M → F} (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f (U \ S)) :
    ∃ g, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ g U ∧ EqOn g f (U \ S) ∧
      ∀ k, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ k U → EqOn k f (U \ S) → EqOn k g U := by
  classical
  choose T hTo hxt hsub g hgd hgf using
    fun x : U => local_hartogs_extension h hS hU hf x.property
  let G : M → F := fun x => if hx : x ∈ U then g ⟨x, hx⟩ x else f x
  have hlocal (x : U) : EqOn G (g x) (T x) := by
    intro y hy
    have hyU : y ∈ U := hsub x hy
    let y' : U := ⟨y, hyU⟩
    have heq : EqOn (g y') (g x) (T y' ∩ T x) := by
      apply eqOn_of_dense_compl ((hTo y').inter (hTo x)) h.dense_compl
        ((hgd y').continuousOn.mono inter_subset_left)
        ((hgd x).continuousOn.mono inter_subset_right)
      intro w hw
      exact (hgf y' ⟨hw.1.1, hw.2⟩).trans (hgf x ⟨hw.1.2, hw.2⟩).symm
    simpa [G, hyU, y'] using heq ⟨hxt y', hy⟩
  have hGd : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ G U := by
    intro x hx
    let x' : U := ⟨x, hx⟩
    have hdiff : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ G (T x') :=
      (hgd x').congr (hlocal x')
    exact (hdiff.contMDiffAt ((hTo x').mem_nhds (hxt x'))).contMDiffWithinAt
  have hGf : EqOn G f (U \ S) := by
    intro x hx
    let x' : U := ⟨x, hx.1⟩
    exact (hlocal x' (hxt x')).trans (hgf x' ⟨hxt x', hx.2⟩)
  refine ⟨G, hGd, hGf, ?_⟩
  intro k hkd hkf
  exact eqOn_of_dense_compl hU h.dense_compl hkd.continuousOn hGd.continuousOn
    (fun x hx => (hkf hx).trans (hGf hx).symm)

end ComplexGeometry
