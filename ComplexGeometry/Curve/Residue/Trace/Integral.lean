module

public import ComplexGeometry.Curve.Residue.Trace.Disc
public import ComplexGeometry.Curve.Residue.Trace.Value
import ComplexGeometry.Curve.Residue.PlaneIntegral
public import ComplexGeometry.Sheaf.Duality.Trace
public import TauCeti.Analysis.Contour.Residue.Basic

/-!
# The trace of a form supported in a disc

Let `τ` be a form of type `(1,1)` that is zero outside a coordinate disc and equal to
`∂̄((1 - χ) k dw)` in it, where `k` has a singularity at the center and `χ` is a cutoff.
The trace of its class is `2πi e(1)` times the residue of `k`.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold CategoryTheory Opposite Set Filter Metric Complex
open scoped ContDiff Manifold Topology Real
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison SerreDuality TauCeti.Contour

namespace ComplexGeometry.ResidueTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
variable (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) {M}

private theorem domain_coordinateDisc {p : M} {R : ℝ} (hR : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) :
    ((show Opens (ComplexTangent.H 1) from (chartDisplay M e p (coordinateDisc p R)).domain) :
      Set (ComplexTangent.H 1)) =
      e.symm ⁻¹' ball (chartAt ℂ p p) R := by
  ext w
  let z := chartAt ℂ p
  have ht : w ∈ (z.transHomeomorph e.toHomeomorph).target ↔ e.symm w ∈ z.target := by
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    rfl
  constructor
  · rintro ⟨hw,hb⟩
    have hb' := ((mem_chartDisplay M e).mp hb).2.2
    change z (z.symm (e.symm w)) ∈ ball (z p) R at hb'
    rwa [z.right_inv (ht.mp hw)] at hb'
  · intro hw
    have hw' : e.symm w ∈ z.target := hR (ball_subset_closedBall hw)
    refine ⟨ht.mpr hw',(mem_chartDisplay M e).mpr ⟨z.map_target hw',z.map_target hw',?_⟩⟩
    change z (z.symm (e.symm w)) ∈ ball (z p) R
    rwa [z.right_inv hw']

variable [T2Space M] [CompactSpace M]

theorem canonicalTrace_coordinateDisc {p : M} {R : ℝ} (hR₀ : 0 < R)
    (hR : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) (τ : closedDolbeaultForms (ScalarForm.trivialLine (coordinateAtlas ℂ M e)) 1 1)
    (c₀ : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Form (coordinateDisc p R) 1 0)
    (hc₀ : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).dbar (coordinateDisc p R) 1 0 c₀ = (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).restrictForm 1 1 le_top τ.val)
    (hτ : ∀ (a : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Display) (x : M), x ∈ a.base → x ∉ coordinateDisc p R → ∀ i, Form.point τ.val a x i = 0)
    (k : ℂ → ℂ) (χ : ℂ → ℝ)
    (hv : ∀ x ∈ coordinateDisc p R, Form.point c₀ (ScalarForm.display (chartDisplay M e p (coordinateDisc p R))) x 0 =
      (((1 - χ (chartAt ℂ p x) : ℝ) : ℂ) * k (chartAt ℂ p x)) • OneVariable.dw)
    (hk : ∀ z ∈ closedBall (chartAt ℂ p p) R, z ≠ chartAt ℂ p p → AnalyticAt ℂ k z)
    (hχ : ∀ z ∈ closedBall (chartAt ℂ p p) R, ContDiffAt ℝ 1 χ z)
    (hχp : χ =ᶠ[𝓝 (chartAt ℂ p p)] 1) (hχR : ∀ z ∈ sphere (chartAt ℂ p p) R, χ z = 0) :
    canonicalTrace ℂ M e (canonicalDolbeaultEquiv ℂ M e 1 (dolbeaultClass τ)) =
      2 * π * I * e 1 0 * residue k (chartAt ℂ p p) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose (ANNSComparison.pure ℂ M e)
  let a : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Inside ⊤ := ⟨chartDisplay M e p (coordinateDisc p R),le_top⟩
  let α := (ScalarForm.multiply (coordinateAtlas ℂ M e)).wedge τ.val
    (ScalarForm.unitForm (coordinateAtlas ℂ M e) ⊤)
  let a' : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Inside ⊤ := ⟨ScalarForm.display a.val,le_top⟩
  have h₁ : canonicalTrace ℂ M e (canonicalDolbeaultEquiv ℂ M e 1 (dolbeaultClass τ)) =
      Hodge.integral g α := canonicalTrace_dolbeault ℂ M e g _
  have h₂ := Hodge.integral_chart g α a' ?_
  · refine h₁.trans (h₂.trans ?_)
    let z := chartAt ℂ p
    let F : ℂ → ℂ := fun y ↦ ((1 - χ y : ℝ) : ℂ) * k y
    let b : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Inside (coordinateDisc p R) := ⟨ScalarForm.display a.val,fun _ h ↦ h.2⟩
    have hx (w : ComplexTangent.H 1) (hw : w ∈ (show Opens (ComplexTangent.H 1) from a.val.domain)) :
        a.val.e.symm w ∈ a.val.base ∧ a.val.e (a.val.e.symm w) = w :=
      ⟨a.val.from_domain hw,a.val.e.right_inv hw.1⟩
    -- the coefficient of `c₀` in the coordinate `w`
    have hc : ∀ w ∈ (show Opens (ComplexTangent.H 1) from a.val.domain),
        Bidegree.evaluate (show Opens (ComplexTangent.H 1) from a.val.domain) w (c₀.val b 0) =
          (F ∘ e.symm) w • OneVariable.dw := by
      intro w hw
      obtain ⟨hb,he⟩ := hx w hw
      have h := (Form.point_eq c₀ (ScalarForm.display a.val) b.property hb 0).symm.trans (hv _ hb.2)
      have hz : z (a.val.e.symm w) = e.symm w := by
        have h' : e (z (a.val.e.symm w)) = w := he
        rw [← h',e.symm_apply_apply,h']
      rw [show chartAt ℂ p (a.val.e.symm w) = e.symm w from hz] at h
      refine Eq.trans ?_ h
      exact congrArg (fun u ↦ Bidegree.evaluate
        (show Opens (ComplexTangent.H 1) from a.val.domain) u (c₀.val b 0)) he.symm
    have hd : ∀ w ∈ (show Opens (ComplexTangent.H 1) from a.val.domain),
        Bidegree.density 1 (Bidegree.evaluate a'.val.domain w (α.val a')) =
          Complex.I * Wirtinger.Db (F ∘ e.symm) w (OneOne.e 0) := by
      intro w hw
      obtain ⟨hb,he⟩ := hx w hw
      refine Eq.trans ?_ (OneVariable.density_onForms (c₀.val b 0) (F ∘ e.symm) hc hw)
      refine congrArg (Bidegree.density 1) ?_
      have h₃ := ScalarForm.evaluate_multiply_unitForm τ.val a hb
      have h₄ : Form.point τ.val (ScalarForm.display a.val) (a.val.e.symm w) 0 =
          Form.point ((ScalarForm.trivialLine (coordinateAtlas ℂ M e)).dbar (coordinateDisc p R) 1 0 c₀) (ScalarForm.display a.val) (a.val.e.symm w) 0 := by
        rw [hc₀]
        exact (Form.point_restrict _ _ le_top hb hb.2 0).symm
      have h₅ := Form.point_eq ((ScalarForm.trivialLine (coordinateAtlas ℂ M e)).dbar (coordinateDisc p R) 1 0 c₀) (ScalarForm.display a.val)
        b.property hb 0
      have h₆ := h₃.trans (h₄.trans h₅)
      refine (congrArg (fun u ↦ Bidegree.evaluate a'.val.domain u (α.val a')) he.symm).trans
        (h₆.trans ?_)
      exact congrArg (fun u ↦ Bidegree.evaluate (show Opens (ComplexTangent.H 1) from a.val.domain) u
        (Bidegree.onForms _ .anti (c₀.val b 0))) he
    have hp : z p ∈ ball (z p) R := mem_ball_self hR₀
    have h₇ := PlaneResidue.integral_density e hp hk hχ hχp hχR
    rw [← domain_coordinateDisc e hR] at h₇
    have h₈ : (2 : ℂ) ^ 1 * ∫ w in ((show Opens (ComplexTangent.H 1) from a.val.domain) :
        Set (ComplexTangent.H 1)), Bidegree.density 1 (Bidegree.evaluate a'.val.domain w (α.val a')) =
          e 1 0 * (2 * π * Complex.I * residue k (chartAt ℂ p p)) := by
      rw [pow_one,← MeasureTheory.integral_const_mul]
      refine Eq.trans ?_ h₇
      exact MeasureTheory.setIntegral_congr_fun
        (show Opens (ComplexTangent.H 1) from a.val.domain).isOpen.measurableSet
          fun w hw ↦ congrArg (2 * ·) (hd w hw)
    refine Eq.trans h₈ ?_
    ring
  · intro y hy
    obtain ⟨d,hd⟩ := Hodge.inside (ScalarForm.trivialLine (coordinateAtlas ℂ M e)) (U := ⊤) (x := y) trivial
    have hy' : y ∉ coordinateDisc p R := fun h ↦ hy ((mem_chartDisplay M e).mpr ⟨h.1,h⟩)
    let d' : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Inside ⊤ := ⟨ScalarForm.display d.val,d.property⟩
    refine (Hodge.value_eq g α d' hd).trans ?_
    have h₃ := (ScalarForm.evaluate_multiply_unitForm τ.val d hd).trans
      (hτ (ScalarForm.display d.val) y hd hy' 0)
    refine (congrArg (Hodge.quotient ((d'.val.baseMetric g).m (d'.val.e y))) h₃).trans ?_
    rw [Hodge.quotient,map_zero,zero_div]

end ComplexGeometry.ResidueTrace
