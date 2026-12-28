module

public import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Proper discontinuity for a quotient covering with Hausdorff base
-/

public section

open Set Filter
open scoped Topology

namespace ComplexGeometry

/-- Compact sets upstairs meet only finitely many translates of one
another under the covering group. -/
theorem properlyDiscontinuousSMul_of_quotient_covering
    {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Group G] [MulAction G X] {p : X → Y} (hp : IsQuotientCoveringMap p G) :
    ProperlyDiscontinuousSMul G X := by
  classical
  let : ContinuousConstSMul G X := hp.toContinuousConstSMul
  let : IsCancelSMul G X := hp.isCancelSMul
  constructor
  intro K L hK hL
  let D : Set (X × X) := {q | p q.1 = p q.2}
  have hD : IsClosed D := isClosed_eq (hp.continuous.comp continuous_fst)
    (hp.continuous.comp continuous_snd)
  let C : Set (X × X) := (K ×ˢ L) ∩ D
  have hC : IsCompact C := (hK.prod hL).inter_right hD
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hex (q : C) : ∃ g : G, g • q.val.1 = q.val.2 := by
    exact hp.apply_eq_iff_mem_orbit.mp q.property.2.symm
  choose F hF using hex
  have hlocal : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    obtain ⟨U, hU, hdis⟩ := hp.disjoint q.val.1
    have hV : {y : X | (F q)⁻¹ • y ∈ U} ∈ 𝓝 q.val.2 := by
      have hcont : Continuous (fun y : X ↦ (F q)⁻¹ • y) := continuous_const_smul _
      apply hcont.continuousAt.preimage_mem_nhds
      simpa [← hF q] using hU
    filter_upwards [((continuous_fst.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds hU),
      ((continuous_snd.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds hV)] with r hr1 hr2
    have hdis' : (F q)⁻¹ * F r = 1 := by
      apply hdis
      refine ⟨(F q)⁻¹ • r.val.2, ⟨?_, hr2⟩⟩
      exact ⟨r.val.1, hr1, by simp [mul_smul, hF r]⟩
    exact (inv_mul_eq_one.mp hdis').symm
  have hfinite := hlocal.range_finite
  apply hfinite.subset
  intro g hg
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hg
  have hproj : p (g • x) = p x := by
    apply hp.apply_eq_iff_mem_orbit.mpr
    exact ⟨g, rfl⟩
  let q : C := ⟨(x, g • x), ⟨⟨hx, hy⟩, hproj.symm⟩⟩
  refine ⟨q, ?_⟩
  exact IsCancelSMul.right_cancel _ _ x (hF q)

end ComplexGeometry
