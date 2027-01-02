module

import ComplexGeometry.Divisor.LineBundle.DivisorHom
public import ComplexGeometry.Curve.Canonical.OneFormCoordinates
public import ComplexGeometry.Curve.Divisor.WeilComparison
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Twist
public import ComplexGeometry.Curve.Divisor.Section.DivisorSections
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Meromorphic one-forms as maps to the canonical line

A differential with divisor bounded below by `D` gives a holomorphic
map from the divisor line to the canonical line. The map is determined
by its pointwise coefficients away from the support of `D`.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

open LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T1Space B] (D : Function.locallyFinsupp B ℤ)

theorem existsUnique_hom_of_differentialSection (η : differentialSections (-toWeil D) ⊤) :
    ∃! s : (line D).Hom (canonicalLine ℂ B),
      EqOn s.val (oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) η)) (regularSet D) := by
  let form := differentialSections.toOneForm (-toWeil D) η
  apply (existsUnique_hom_iff D (canonicalLine ℂ B) (oneFormCoefficients B form)).mpr
  constructor
  · intro b hb
    apply (analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b)).mp
    apply (analyticAt_congr (canonicalLine_coeff_oneForm form b)).mpr
    apply (OneForm.holomorphicAt_def form b).mp
    exact (differentialSections.isDifferentialSectionAt_toOneForm η b).holomorphicAt (by simp [hb])
  · intro b
    have hb := differentialSections.isDifferentialSectionAt_toOneForm η b
    constructor
    · exact (curveMeromorphicAt_oneForm_iff form b).mpr hb.meromorphicAt
    · change (D b : WithTop ℤ) ≤ curveMeromorphicOrderAt
        ((canonicalLine ℂ B).coeff (oneFormCoefficients B form) b) b
      rw [curveMeromorphicOrderAt_oneForm]
      simpa using hb.neg_le_order

theorem existsUnique_differentialSection_of_hom (s : (line D).Hom (canonicalLine ℂ B)) :
    ∃! η : differentialSections (-toWeil D) ⊤,
      EqOn s.val (oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) η)) (regularSet D) := by
  let form : OneForm B := (oneFormCoefficients B).symm s.val
  have hform : oneFormCoefficients B form = s.val := (oneFormCoefficients B).apply_symm_apply s.val
  have hu : ∃! t : (line D).Hom (canonicalLine ℂ B), EqOn t.val s.val (regularSet D) := by
    refine ⟨s, fun _ _ ↦ rfl, ?_⟩
    intro t ht
    apply ((line D).homLine (canonicalLine ℂ B)).eq_of_dense (dense_regularSet D)
    exact ht
  have hdata := (existsUnique_hom_iff D (canonicalLine ℂ B) s.val).mp hu
  have hm : ∀ b, form.MeromorphicAt b := by
    intro b
    apply (curveMeromorphicAt_oneForm_iff form b).mp
    rw [hform]
    exact (hdata.2 b).1
  have ho : ∀ b, ((-(-toWeil D) b : ℤ) : WithTop ℤ) ≤ form.order b := by
    intro b
    rw [← curveMeromorphicOrderAt_oneForm form b, hform]
    have horder := (hdata.2 b).2
    change (D b : WithTop ℤ) ≤ curveMeromorphicOrderAt ((canonicalLine ℂ B).coeff s.val b) b at horder
    simpa using horder
  let η := differentialSections.normalize (-toWeil D) form hm ho
  have he (b : B) : ∀ᶠ y in 𝓝[≠] b,
      differentialSections.toOneForm (-toWeil D) η y = form y :=
    differentialSections.toOneForm_normalize_eventuallyEq hm ho b
  have hreg : EqOn s.val (oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) η))
      (regularSet D) := by
    intro b hb
    have hb0 : D b = 0 := hb
    have hw : form.HolomorphicAt b := by
      apply (OneForm.holomorphicAt_def form b).mpr
      apply (analyticAt_congr (canonicalLine_coeff_oneForm form b)).mp
      apply (analyticAt_symm_curveChart_iff b (mem_chart_source ℂ b)).mpr
      have hhol := hdata.1 b hb0
      change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ ((canonicalLine ℂ B).coeff s.val b) b at hhol
      simpa only [hform] using hhol
    have hη : (differentialSections.toOneForm (-toWeil D) η).HolomorphicAt b :=
      (differentialSections.isDifferentialSectionAt_toOneForm η b).holomorphicAt (by simp [hb0])
    have heq := hη.apply_eq_of_eventually hw (he b)
    have hcoeff : oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) η) b =
        oneFormCoefficients B form b := by
      rw [oneFormCoefficients_apply, oneFormCoefficients_apply]
      apply (OneForm.coeff_eq_iff _ (chart_mem_maximalAtlas b) (mem_chart_source ℂ b)).mpr
      rw [heq]
      exact (OneForm.coeff_eq_iff form (chart_mem_maximalAtlas b) (mem_chart_source ℂ b)).mp rfl
    rw [hcoeff, hform]
  refine ⟨η, hreg, ?_⟩
  intro ζ hζ
  apply differentialSections.ext_of_eventually_nhdsNE_toOneForm
  intro b
  have hnear := (toWeil D).eventually_eq_zero_nhdsNE b
  filter_upwards [hnear, he b] with y hy hηy
  have hy0 : D y = 0 := by simpa using hy
  have hc : oneFormCoefficients B (differentialSections.toOneForm (-toWeil D) ζ) y =
      oneFormCoefficients B form y := by
    have hzy := (hζ hy0).symm
    rw [hform]
    exact hzy
  have hform (α β : OneForm B) (hc : oneFormCoefficients B α y = oneFormCoefficients B β y) :
      α y = β y := by
    rw [oneFormCoefficients_apply, oneFormCoefficients_apply] at hc
    have ha := (OneForm.coeff_eq_iff α (chart_mem_maximalAtlas y) (mem_chart_source ℂ y)).mp rfl
    have hb := (OneForm.coeff_eq_iff β (chart_mem_maximalAtlas y) (mem_chart_source ℂ y)).mp rfl
    rw [hc] at ha
    exact ha.symm.trans hb
  exact (hform _ _ hc).trans hηy.symm

end ComplexGeometry.CurveDivisor
