module

public import ComplexGeometry.Analysis.Dolbeault.RealAtlas
public import ANNS.ChapterIII.FormDisplay

/-! # Smoothness in an admissible complex chart -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Function Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Classical ContDiff Manifold Topology

namespace ComplexGeometry.DolbeaultRealAtlas

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {A : Atlas X} (b : A.Pure n)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {c : OpenPartialHomeomorph X (H m)} (hc : A.Admits ⟨m,c⟩)

include hc in
/-- The same smooth germ can be read in any admissible complex chart. -/
theorem contMDiffAt_iff_chart {f : X → F} {x : X} (hx : x ∈ c.source) :
    letI := charted b
    ContMDiffAt 𝓘(ℝ,RealModel n) 𝓘(ℝ,F) ∞ f x ↔
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := by
  let := charted b
  let := smooth b ∞
  have hdim : m = n := (Atlas.dim_eq hc hx).symm.trans (b x)
  subst m
  have hd := (Atlas.Pure.transition hc (b.admitted x)).forward (c x)
    ⟨c.map_source hx, by simpa [c.left_inv hx] using b.mem x⟩
  have hr := (Atlas.Pure.transition (b.admitted x) hc).forward (b.coord x x)
    ⟨(b.coord x).map_source (b.mem x), by simpa [(b.coord x).left_inv (b.mem x)] using hx⟩
  rw [contMDiffAt_iff_source]
  simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt, extChartAt_coe, extChartAt_coe_symm, id_comp]
  change ContDiffAt ℝ ∞ (f ∘ (coord b x).symm) (coord b x x) ↔ _
  let g : H n → RealModel n := (toComplex n).symm ∘ (b.coord x) ∘ c.symm
  let k : RealModel n → H n := c ∘ (b.coord x).symm ∘ toComplex n
  have hg : ContDiffAt ℝ ∞ g (c x) :=
    (toComplex n).symm.contDiff.contDiffAt.comp _ (hd.contDiffAt.restrict_scalars ℝ)
  have hk : ContDiffAt ℝ ∞ k (coord b x x) := by
    change ContDiffAt ℝ ∞ (c ∘ (b.coord x).symm ∘ toComplex n) _
    have h := (hr.contDiffAt (n := ∞)).restrict_scalars ℝ
    have hbase : toComplex n (coord b x x) = b.coord x x := by
      simp [coord, toComplex, Atlas.Paired.coord]
    rw [← hbase] at h
    exact h.comp _ (toComplex n).contDiff.contDiffAt
  have hvalue : g (c x) = coord b x x := by
    simp [g, coord, toComplex, Atlas.Paired.coord, c.left_inv hx]
  have kvalue : k (coord b x x) = c x := by
    simp [k, coord, toComplex, Atlas.Paired.coord, (b.coord x).left_inv (b.mem x)]
  constructor
  · intro hf
    rw [← hvalue] at hf
    have h := hf.comp (c x) hg
    apply h.congr_of_eventuallyEq
    filter_upwards [((c.symm.trans (b.coord x)).open_source.mem_nhds
      (show c x ∈ (c.symm.trans (b.coord x)).source from
        ⟨c.map_source hx, by simpa [c.left_inv hx] using b.mem x⟩))] with y hy
    have hl : (b.coord x).symm ((b.coord x) (c.symm y)) = c.symm y :=
      (b.coord x).left_inv hy.2
    simp [Function.comp_def, g, coord, toComplex, Atlas.Paired.coord, hl]
  · intro hf
    rw [← kvalue] at hf
    have h := hf.comp (coord b x x) hk
    apply h.congr_of_eventuallyEq
    have hm : toComplex n (coord b x x) ∈ ((b.coord x).symm.trans c).source := by
      simpa [coord, toComplex, Atlas.Paired.coord, (b.coord x).left_inv (b.mem x)] using
        (show b.coord x x ∈ ((b.coord x).symm.trans c).source from
          ⟨(b.coord x).map_source (b.mem x), by simpa [(b.coord x).left_inv (b.mem x)] using hx⟩)
    filter_upwards [(((b.coord x).symm.trans c).open_source.preimage (toComplex n).continuous).mem_nhds hm] with y hy
    have hl : c.symm (c ((b.coord x).symm (toComplex n y))) =
        (b.coord x).symm (toComplex n y) := c.left_inv hy.2
    simp [Function.comp_def, k, coord, toComplex, Atlas.Paired.coord] at hl ⊢
    exact congrArg f hl.symm

include hc in
/-- On an open set in an admissible chart, manifold smoothness is exactly
smoothness of the coordinate expression on its image. -/
theorem contMDiffOn_iff_chart {U : Set X} (hU : IsOpen U) (hUc : U ⊆ c.source)
    (f : X → F) :
    (letI := charted b
     ContMDiffOn 𝓘(ℝ,RealModel n) 𝓘(ℝ,F) ∞ f U) ↔
      ContDiffOn ℝ ∞ (f ∘ c.symm) (c '' U) := by
  let := charted b
  let := smooth b ∞
  have hV : IsOpen (c '' U) := c.isOpen_image_of_subset_source hU hUc
  constructor
  · intro hf z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ((contMDiffAt_iff_chart b hc (hUc hx)).mp
      ((hf x hx).contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  · intro hf x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_iff_chart b hc (hUc hx)).mpr
    exact (hf (c x) ⟨x,hx,rfl⟩).contDiffAt (hV.mem_nhds ⟨x,hx,rfl⟩)

section Display

variable {r : ℕ} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (a : P.Display)

/-- The display domain is the image of its base in the admitted chart. -/
theorem display_domain_eq_image : (a.domain : Set (H a.dim)) = a.e '' (a.base : Set X) := by
  ext y
  constructor
  · intro hy
    exact ⟨a.e.symm y, a.from_domain hy, a.e.right_inv hy.1⟩
  · rintro ⟨x,hx,rfl⟩
    exact a.to_domain hx

/-- Smoothness on the display base is smoothness in its coefficient chart. -/
theorem contMDiffOn_iff_display (f : X → F) :
    (letI := charted b
     ContMDiffOn 𝓘(ℝ,RealModel n) 𝓘(ℝ,F) ∞ f (a.base : Set X)) ↔
      ContDiffOn ℝ ∞ (f ∘ a.e.symm) (a.domain : Set (H a.dim)) := by
  rw [display_domain_eq_image a]
  exact contMDiffOn_iff_chart b a.admitted a.base.isOpen (fun _ h ↦ a.source h) f

end Display

end ComplexGeometry.DolbeaultRealAtlas
