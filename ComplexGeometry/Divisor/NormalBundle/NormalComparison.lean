module

import ComplexGeometry.Divisor.NormalBundle.NormalChart
public import ComplexGeometry.LineBundle.Morphism.Iso
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection

/-!
# The canonical comparison of two normal projections

The map defined by the identity of the tangent quotient is holomorphic.
Locally it is the quotient of the two projected values of a single vector.
-/

@[expose] public noncomputable section

open Function Filter Module IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.NormalProjection

variable {F E X M ι κ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : X → M} {L : LineCocycle F X ι} {K : LineCocycle F X κ}
  (P : NormalProjection E i L) (Q : NormalProjection E i K)

/-- The multiplier at `x` from the line of `P` to the line of `Q` induced by the identity of the
tangent quotient. It satisfies `P.comparison Q x * P.project x v = Q.project x v`, by
`comparison_apply`. -/
def comparison (x : X) : ℂ := Q.quotientEquiv x ((P.quotientEquiv x).symm 1)

theorem comparison_ne_zero (x : X) : P.comparison Q x ≠ 0 := by
  simp [comparison]

theorem comparison_apply (x : X) (v : E) :
    P.comparison Q x * P.project x v = Q.project x v := by
  let d := (P.quotientEquiv x).symm.trans (Q.quotientEquiv x)
  have hd (c : ℂ) : c * d 1 = d c := by
    simpa only [smul_eq_mul,mul_one] using (map_smul d c (1 : ℂ)).symm
  change d 1 * _ = _
  rw [mul_comm,hd,← P.quotientEquiv_mk,← Q.quotientEquiv_mk]
  simp only [d,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem comparison_mem : P.comparison Q ∈ (L.homLine K).sections := by
  apply (L.mem_hom_iff_at_index K).mpr
  intro a
  obtain ⟨v,hv⟩ := P.chart_surjective (a := a) (x := a)
    (mem_chart_source E _) (L.mem_domain _) 1
  have hn : normalChart L i P.project a a v ≠ 0 := hv.symm ▸ one_ne_zero
  apply ((Q.regular a v).div₀ (P.regular a v) hn).congr_of_eventuallyEq
  filter_upwards [(P.regular a v).continuousAt.eventually_ne hn,
    (L.domain _).isOpen.mem_nhds (L.mem_domain a)] with x hx hl
  apply (eq_div_iff hx).mpr
  rw [div_mul_eq_mul_div,div_eq_iff (L.factor_ne_zero (L.mem_domain x) hl)]
  simp only [normalChart,LineCocycle.coeff,LinearMap.smul_apply,
    LinearMap.comp_apply,smul_eq_mul]
  rw [← P.comparison_apply Q]
  ring

/-- The canonical isomorphism preserving the quotient projections. -/
def comparisonIso : L.Iso K where
  hom := ⟨_,P.comparison_mem Q⟩
  ne_zero := P.comparison_ne_zero Q

theorem comparisonIso_apply (x : X) (v : E) :
    (P.comparisonIso Q).hom.val x * P.project x v = Q.project x v :=
  P.comparison_apply Q x v

theorem existsUnique_comparison :
    ∃! d : L.Iso K, ∀ x v, d.hom.val x * P.project x v = Q.project x v := by
  refine ⟨P.comparisonIso Q,P.comparisonIso_apply Q,fun d hd ↦ ?_⟩
  apply LineCocycle.Iso.ext
  apply Subtype.ext
  funext x
  obtain ⟨v,hv⟩ := P.surjective x 1
  simpa only [hv,mul_one] using (hd x v).trans (P.comparisonIso_apply Q x v).symm

end ComplexGeometry.NormalProjection
