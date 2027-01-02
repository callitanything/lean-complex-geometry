module

public import ComplexGeometry.Curve.Divisor.DivisorLine
import ComplexGeometry.LineBundle.Section.DenseExtension
import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.Curve.Germ.CurvePole
import ComplexGeometry.Curve.Germ.CurveFactor
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Meromorphic description of sections of a divisor line

A function is specified on the complement of the support. Its values
on the support never enter the pole test or the uniqueness statement.
A negative multiplicity imposes a zero.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [T1Space B]
  (D : Function.locallyFinsupp B ℤ) {a b x : B}
  [IsManifold 𝓘(ℂ) ∞ B]

/-- Complement of the support of the divisor. -/
def regularSet : Set B := {x | D x = 0}

omit [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem isOpen_regularSet : IsOpen (regularSet D) := by
  have he : regularSet D = (Function.support D)ᶜ := by
    ext x
    simp [regularSet]
  rw [he]
  exact (D.closedSupport isClosed_univ).isOpen_compl

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem dense_regularSet : Dense (regularSet D) := by
  apply dense_iff_inter_open.mpr
  intro U hU ⟨a, ha⟩
  let W : Set B := U ∩ domain D a
  have hW : IsOpen W := hU.inter (domain D a).isOpen
  have haW : a ∈ W := ⟨ha, mem_domain D a⟩
  have hsub : W ⊆ (chartAt ℂ a).source := fun _ h ↦ h.2.1
  have hIm : IsOpen (chartAt ℂ a '' W) := (chartAt ℂ a).isOpen_image_of_subset_source hW hsub
  have hnon : (chartAt ℂ a '' W).Nonempty := ⟨chartAt ℂ a a, a, haW, rfl⟩
  obtain ⟨z, hzW, hza⟩ := (dense_compl_singleton (chartAt ℂ a a)).inter_open_nonempty _ hIm hnon
  obtain ⟨x, hxW, rfl⟩ := hzW
  refine ⟨x, hxW.1, ?_⟩
  apply eq_zero_of_mem_domain D hxW.2
  intro he
  apply hza
  simp [he]

/-- Pole bound in a frame centered at a point of the support. -/
theorem section_pole_bound {f : B → ℂ} {s : (line D).sections}
    (h : EqOn s.val f (regularSet D)) (b : B) :
    CurveMeromorphicAt f b ∧ -(D b : WithTop ℤ) ≤ curveMeromorphicOrderAt f b := by
  apply curveMeromorphicAt_pole_iff.mpr
  let g := (line D).coeff s.val b
  have hb : b ∈ (line D).domain b := mem_domain D b
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b :=
    (((line D).mem_sections_iff.mp s.property) b b hb).contMDiffAt
      (((line D).domain b).isOpen.mem_nhds hb)
  refine ⟨g, hg, ?_⟩
  have hdom : ∀ᶠ z in 𝓝 b, z ∈ domain D b := (domain D b).isOpen.mem_nhds (mem_domain D b)
  filter_upwards [hdom.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
  have hreg : z ∈ regularSet D := eq_zero_of_mem_domain D hz hne
  change (line D).coeff s.val b z = curveParameter b z ^ D b * f z
  rw [coeff_of_ne D s.val hz hne, h hreg]
  rfl

/-- Holomorphicity off the support is needed separately to control the
specified point values there. -/
theorem existsUnique_section_iff (f : B → ℂ) :
    (∃! s : (line D).sections, EqOn s.val f (regularSet D)) ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ f (regularSet D) ∧
      ∀ b : B, D b ≠ 0 →
        CurveMeromorphicAt f b ∧ -(D b : WithTop ℤ) ≤ curveMeromorphicOrderAt f b := by
  constructor
  · rintro ⟨s, hs, _⟩
    constructor
    · intro b hb
      have hdom : b ∈ (line D).domain b := mem_domain D b
      have hcoeff := (((line D).mem_sections_iff.mp s.property) b b hdom).contMDiffAt
        (((line D).domain b).isOpen.mem_nhds hdom)
      apply ContMDiffAt.contMDiffWithinAt
      apply hcoeff.congr_of_eventuallyEq
      filter_upwards [((line D).domain b).isOpen.mem_nhds hdom,
        (isOpen_regularSet D).mem_nhds hb] with z hz hreg
      rw [coeff_of_eq_zero D s.val hz hb]
      exact (hs hreg).symm
    · intro b _
      exact section_pole_bound D hs b
  · rintro ⟨hf, hbound⟩
    apply (line D).existsUnique_section_of_dense_local (dense_regularSet D)
    intro b
    have hlocal : ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b ∧
        (D b = 0 → g b = f b) ∧
        ∀ᶠ z in 𝓝 b, z ≠ b → g z = equation D b z * f z := by
      by_cases hb : D b = 0
      · refine ⟨f, (hf b hb).contMDiffAt ((isOpen_regularSet D).mem_nhds hb), fun _ ↦ rfl, ?_⟩
        filter_upwards [] with z hz
        simp [equation, hb]
      · obtain ⟨g, hg, he⟩ := curveMeromorphicAt_pole_iff.mp (hbound b hb)
        refine ⟨g, hg, (fun hzero ↦ (hb hzero).elim), ?_⟩
        have hh := eventually_nhdsWithin_iff.mp he
        filter_upwards [hh] with z hz hne
        simpa [equation] using hz hne
    obtain ⟨g, hg, he0, he⟩ := hlocal
    have hnear := inter_mem (inter_mem (eventually_contMDiffAt_curve hg) he)
      ((domain D b).isOpen.mem_nhds (mem_domain D b))
    obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.mp hnear
    let U : Opens B := ⟨V, hVo⟩
    have hU : U ≤ (line D).domain b := fun z hz ↦ (hV hz).2
    let G : HolomorphicFunction ℂ U := ⟨g ∘ Subtype.val, fun y ↦
      ((hV y.property).1.1).comp y contMDiff_subtypeVal.contMDiffAt⟩
    let s := ((line D).localCoeffEquiv hU).symm G
    refine ⟨U, hbV, s, ?_⟩
    intro y hy
    have hc := congrFun (congrArg DFunLike.coe (((line D).localCoeffEquiv hU).apply_symm_apply G)) y
    rw [LineCocycle.localCoeffEquiv_apply] at hc
    change factor D y.val b y.val * s.val y = g y.val at hc
    by_cases hyb : y.val = b
    · subst b
      have hzero : D y.val = 0 := hy
      simpa [factor, he0 hzero] using hc
    · have heq := (hV y.property).1.2 hyb
      have hzero : D y.val = 0 := hy
      have heq0 : equation D y.val y.val = 1 := by simp [equation, hzero]
      have hne : equation D b y.val ≠ 0 :=
        equation_ne_zero D (hU y.property) (mem_domain D y.val) (Ne.symm hyb)
      have hfactor : factor D y.val b y.val = equation D b y.val := by
        simp [factor, hyb, heq0]
      rw [hfactor, heq] at hc
      exact mul_left_cancel₀ hne hc

end ComplexGeometry.CurveDivisor
