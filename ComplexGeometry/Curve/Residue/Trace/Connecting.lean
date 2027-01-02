module

import ComplexGeometry.Curve.Residue.Trace.Cutoff
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.ClassOfLifts
public import ComplexGeometry.Curve.Residue.Trace.Disc
public import ComplexGeometry.Curve.Residue.Trace.Value
public import ComplexGeometry.Sheaf.Duality.Trace
public import TauCeti.Analysis.Contour.Residue.Basic
import ComplexGeometry.Curve.Residue.Trace.Integral
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Cutoff

/-!
# The trace of a class given by a singularity

Let `κ` be a section of the canonical line on a punctured disc, with coefficient `k`.
A cutoff gives a closed form `τ` of type `(1,1)`, which is `∂̄((1 - χ) κ)` in the disc.
The trace of its class is `2πi e(1)` times the residue of `k`. Suppose that a section
`t` of a sheaf has a lift on the disc and one outside the center, and that the lift
outside the center minus the lift on the disc is `-κ`. Then the connecting class of `t`
is the negative of the class of `τ`.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold CategoryTheory CategoryTheory.Limits Opposite Set Filter Metric
open scoped ContDiff Manifold Topology Real
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII
open HolBundle HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison SerreDuality TauCeti.Contour

namespace ComplexGeometry.ResidueTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [T2Space M] [CompactSpace M]
variable (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))

set_option maxHeartbeats 400000 in
/-- The form `τ` given by a cutoff, its local primitives, the value `-χ k dw` of the
primitive outside the center, and the trace. The form `τ` vanishes outside the
punctured disc. -/
theorem exists_cutoffForm {p : M} {R s : ℝ} (hR₀ : 0 < R)
    (hR : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) (hs : s < R) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχp : χ =ᶠ[𝓝 (chartAt ℂ p p)] 1)
    (hχ₀ : ∀ z, z ∉ closedBall (chartAt ℂ p p) s → χ z = 0) {k : ℂ → ℂ}
    (hk : ∀ z ∈ closedBall (chartAt ℂ p p) R, z ≠ chartAt ℂ p p → AnalyticAt ℂ k z)
    (κ : ((canonicalLine ℂ M).restrict (coordinateDisc p R ⊓ pointComplement p)).sections)
    (hκ : ∀ x, ((canonicalLine ℂ M).restrict (coordinateDisc p R ⊓ pointComplement p)).coeff κ.val p x =
      k (chartAt ℂ p x.val)) :
    ∃ (τ : closedDolbeaultForms (ScalarForm.trivialLine (coordinateAtlas ℂ M e)) 1 1) (c₀ : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Form (coordinateDisc p R) 1 0)
      (c₁ : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Form (pointComplement p) 1 0),
      (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).dbar (coordinateDisc p R) 1 0 c₀ = (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).restrictForm 1 1 le_top τ.val ∧
      (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).dbar (pointComplement p) 1 0 c₁ = (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).restrictForm 1 1 le_top τ.val ∧
      (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).restrictForm 1 0 inf_le_right c₁ - (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).restrictForm 1 0 inf_le_left c₀ =
        -(show FormSheaf.closedSubmodule (ScalarForm.trivialLine (coordinateAtlas ℂ M e)) 1 0 (coordinateDisc p R ⊓ pointComplement p) from
          (canonicalReading ℂ M e).hom.val.app (op (coordinateDisc p R ⊓ pointComplement p)) κ).val ∧
      (∀ x ∈ coordinateDisc p R ⊓ pointComplement p, ∀ i, Form.point c₁
        (ScalarForm.display (chartDisplay M e p (coordinateDisc p R ⊓ pointComplement p))) x i =
          (-(χ (chartAt ℂ p x) : ℂ) * k (chartAt ℂ p x)) • OneVariable.dw) ∧
      (∀ (a : (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).Display) (x : M), x ∈ a.base → x ∉ coordinateDisc p R ⊓ pointComplement p → ∀ i,
        Form.point τ.val a x i = 0) ∧
      canonicalTrace ℂ M e (canonicalDolbeaultEquiv ℂ M e 1 (dolbeaultClass τ)) =
        2 * π * Complex.I * e 1 0 * residue k (chartAt ℂ p p) := by
  let z := chartAt ℂ p
  let V := coordinateDisc p R ⊓ pointComplement p
  let w : FormSheaf.closedSubmodule (ScalarForm.trivialLine (coordinateAtlas ℂ M e)) 1 0 V :=
    (canonicalReading ℂ M e).hom.val.app (op V) κ
  have hp : p ∈ coordinateDisc p R := ⟨mem_chart_source ℂ p,mem_ball_self hR₀⟩
  have hU := coordinateDisc_sup_pointComplement (p := p) hR₀
  have hc : ∀ᶠ y in 𝓝 p, chartCutoff p χ y = 1 := by
    filter_upwards [z.open_source.mem_nhds (mem_chart_source ℂ p),
      (z.continuousAt (mem_chart_source ℂ p)).eventually hχp] with y hy hy'
    rw [chartCutoff_of_mem χ hy,hy',Pi.one_apply,Complex.ofReal_one]
  obtain ⟨c₀,c₁,τ,hc₀,hc₁,hd,hv₀,hz₀,hv₁,hτ⟩ := FormSheaf.exists_cutoff (P := ScalarForm.trivialLine (coordinateAtlas ℂ M e)) w.val
    (ρ := chartCutoff p χ) (V := V) rfl hU w.property
      (fun x hx hv ↦ by
        have hxp : x = p := by
          by_contra h
          exact hv ⟨hx,h⟩
        rw [hxp]
        exact hc)
      (fun x hx hv ↦ chartCutoff_eventually_zero hR hs hχ₀ fun h ↦ hv ⟨h,hx⟩)
      (smoothOn_chartCutoff e hR hs hχ₀ hχ)
  let τ' : closedDolbeaultForms (ScalarForm.trivialLine (coordinateAtlas ℂ M e)) 1 1 := topForm (ANNSComparison.pure ℂ M e) τ
  refine ⟨τ',c₀,c₁,hc₀,hc₁,hd,fun x hx i ↦ ?_,hτ,?_⟩
  · have hb : x ∈ (chartDisplay M e p V).base := (mem_chartDisplay M e).mpr ⟨hx.1.1,hx⟩
    refine (hv₁ (ScalarForm.display (chartDisplay M e p V)) x hb hx i).trans ?_
    refine (congrArg ((-chartCutoff p χ x) • ·) (point_canonicalReading M e κ p hb hx i)).trans ?_
    rw [hκ,smul_smul,chartCutoff_of_mem χ hx.1.1]
  refine canonicalTrace_coordinateDisc e hR₀ hR τ' c₀ hc₀ (fun a x hx hu i ↦ hτ a x hx (fun h ↦ hu h.1) i) k χ ?_ hk
    (fun z _ ↦ (hχ.of_le (by simp)).contDiffAt) hχp ?_
  · intro x hx
    have hb : x ∈ (chartDisplay M e p (coordinateDisc p R)).base := (mem_chartDisplay M e).mpr ⟨hx.1,hx⟩
    by_cases hxp : x ∈ V
    · refine (hv₀ (ScalarForm.display (chartDisplay M e p (coordinateDisc p R))) x hb hxp 0).trans ?_
      refine (congrArg ((1 - chartCutoff p χ x) • ·)
        (point_canonicalReading M e κ p hb hxp 0)).trans ?_
      rw [hκ,smul_smul,chartCutoff_of_mem χ hx.1]
      congr 2
      push_cast
      rfl
    · have hxe : x = p := by
        by_contra h
        exact hxp ⟨hx,h⟩
      refine (hz₀ _ x hb hx hxp 0).trans ?_
      rw [hxe,hχp.eq_of_nhds,Pi.one_apply,sub_self,Complex.ofReal_zero,zero_mul,zero_smul]
  · intro w hw
    refine hχ₀ w fun h ↦ ?_
    rw [mem_sphere] at hw
    rw [mem_closedBall,hw] at h
    exact absurd h (not_le.mpr hs)

set_option maxHeartbeats 400000 in
/-- The trace of the connecting class of a section whose lifts on the disc and outside
the center differ by `κ`. The sign comes from the comparison of Dolbeault classes with
connecting maps. -/
theorem canonicalTrace_connecting {p : M} {R : ℝ} (hR₀ : 0 < R)
    (hR : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) {k : ℂ → ℂ}
    (hk : ∀ z ∈ closedBall (chartAt ℂ p p) R, z ≠ chartAt ℂ p p → AnalyticAt ℂ k z)
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})}
    (hT : T.ShortExact) (j : T.X₁ ⟶ additiveSheaf (canonicalLine ℂ M).moduleSheaf)
    (t : T.X₃.obj.obj (op ⊤)) (b₀ : T.X₂.obj.obj (op (coordinateDisc p R)))
    (b₁ : T.X₂.obj.obj (op (pointComplement p)))
    (h₀ : T.g.hom.app (op (coordinateDisc p R)) b₀ = OrderedCech.res T.X₃.obj le_top t)
    (h₁ : T.g.hom.app (op (pointComplement p)) b₁ = OrderedCech.res T.X₃.obj le_top t)
    (a : T.X₁.obj.obj (op (coordinateDisc p R ⊓ pointComplement p)))
    (ha : T.f.hom.app (op (coordinateDisc p R ⊓ pointComplement p)) a =
      OrderedCech.res T.X₂.obj inf_le_left b₀ - OrderedCech.res T.X₂.obj inf_le_right b₁)
    (hκ : ∀ x, ((canonicalLine ℂ M).restrict (coordinateDisc p R ⊓ pointComplement p)).coeff
      (show ((canonicalLine ℂ M).restrict (coordinateDisc p R ⊓ pointComplement p)).sections from
        j.hom.app (op (coordinateDisc p R ⊓ pointComplement p)) a).val p x = k (chartAt ℂ p x.val)) :
    canonicalTrace ℂ M e (Sheaf.H.map j 1 (Sheaf.H.δ hT 0 1 rfl
      ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens (TopCat.of M)))).symm t))) =
        -(2 * π * Complex.I * e 1 0 * residue k (chartAt ℂ p p)) := by
  let χ : ContDiffBump (chartAt ℂ p p) := ⟨R / 4,R / 2,by positivity,by linarith⟩
  let κ : ((canonicalLine ℂ M).restrict (coordinateDisc p R ⊓ pointComplement p)).sections :=
    j.hom.app (op (coordinateDisc p R ⊓ pointComplement p)) a
  obtain ⟨τ,c₀,c₁,hc₀,hc₁,hd,_,_,ht⟩ := exists_cutoffForm e hR₀ hR (s := R / 2) (by linarith) χ.contDiff
    χ.eventuallyEq_one (fun z hz ↦ χ.zero_of_le_dist (not_lt.mp fun h ↦ hz h.le)) hk κ hκ
  let V := coordinateDisc p R ⊓ pointComplement p
  have hn : T.f.hom.app (op V) (-a) = OrderedCech.res T.X₂.obj inf_le_right b₁ -
      OrderedCech.res T.X₂.obj inf_le_left b₀ := by
    rw [map_neg,ha,neg_sub]
  have h := FormSheaf.encodedEquiv_of_lifts ℂ M e
    (Tangent.omegaEncoding (ANNSComparison.pure ℂ M e) 1 (Line.trivial _)) (canonicalFormCoefficients ℂ M e) hT j
    (coordinateDisc_sup_pointComplement hR₀) t b₀ b₁ h₀ h₁ (-a) hn τ c₀ c₁ hc₀ hc₁ ?_
  · refine (congrArg (canonicalTrace ℂ M e) h).trans ?_
    exact (map_neg (canonicalTrace ℂ M e) _).trans (congrArg Neg.neg ht)
  · refine Eq.trans ?_ hd.symm
    have hj : j.hom.app (op V) (-a) = -(show (additiveSheaf (canonicalLine ℂ M).moduleSheaf).obj.obj
        (op V) from κ) := map_neg _ a
    rw [hj]
    exact congrArg Subtype.val (map_neg ((canonicalReading ℂ M e).hom.val.app (op V)).hom κ)

end ComplexGeometry.ResidueTrace
