module

import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
public import ComplexGeometry.Divisor.Multiplicity.SmoothSupportAt
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceEquation
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
import ComplexGeometry.Manifold.Germ.RegularGerm

/-!
# Simple zeros and the smooth points of a reduced curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections} {x : X} {Z : Set X} (e : E ≃ₗ[ℂ] ℂ × ℂ)

include e in
theorem IsHolomorphicSliceAt.mem_hypersurfaceRegularLocus
    (h : IsHolomorphicSliceAt ℂ ℂ E Z x) (hx : x ∈ Z) :
    x ∈ hypersurfaceRegularLocus E Z := by
  obtain ⟨U,f,hu,hf⟩ := h.exists_regular_equation
  have hr := hf x hu
  have hz := hr.zero_iff.mpr hx
  obtain ⟨c,h0,hc,he⟩ := exists_arc_of_regular_germ e hr.regular hz (hr.surjective hz)
  refine ⟨hx,f,hr.regular,hr.eq_zero.mono (fun _ hy ↦ hy.symm),c,h0,hc,?_⟩
  exact (analyticOrderAt_congr (g := id) he).trans isSingleParameter_id.2

namespace LineCocycle

include e in
theorem hasSmoothSupportAt_of_multiplicityAt_eq_one (h : L.multiplicityAt s x = 1) :
    HasSmoothSupportAt s x := by
  intro hz
  have hd := (multiplicityAt_eq_one_iff e hz).mp h
  have hr : IsRegularEquationAt E {y | s.val y = 0} (L.coeff s.val (L.indexAt x)) x := by
    refine ⟨L.mem_sections_iff_at_index.mp s.property x,?_,fun _ ↦ hd⟩
    filter_upwards [(L.domain _).isOpen.mem_nhds (L.mem_domain x)] with y hy
    exact L.coeff_eq_zero_iff s.val hy
  exact hr.slice e hz

namespace IsReducedSection

variable (h : L.IsReducedSection s Z)

include h in
theorem multiplicityAt_eq_one_iff_mem :
    L.multiplicityAt s x = 1 ↔ x ∈ hypersurfaceRegularLocus E Z := by
  constructor
  · intro hm
    obtain ⟨c,h0,hc,he⟩ := exists_orderAlong_eq_multiplicityAt s x
    exact mem_regularLocus_iff_exists_transverseArc.mpr
      ⟨c,h0,(h.orderAlong_eq_one_iff hc).mp (he.trans hm)⟩
  intro hx
  have hz := (h.eq_zero_iff x).mpr hx.1
  obtain ⟨c,rfl,hc⟩ := mem_regularLocus_iff_exists_transverseArc.mp hx
  exact le_antisymm ((multiplicityAt_le_orderAlong s hc.1).trans_eq
    ((h.orderAlong_eq_one_iff hc.1).mpr hc)) (Order.one_le_iff_pos.mpr ((L.multiplicityAt_pos s _).mpr hz))

include e h in
theorem multiplicityAt_eq_one_iff_smooth (hz : s.val x = 0) :
    L.multiplicityAt s x = 1 ↔ HasSmoothSupportAt s x := by
  refine ⟨hasSmoothSupportAt_of_multiplicityAt_eq_one e,fun hs ↦ ?_⟩
  have he : {y | s.val y = 0} = Z := Set.ext (fun y ↦ h.eq_zero_iff y)
  rw [h.multiplicityAt_eq_one_iff_mem,← he]
  exact (hs hz).mem_hypersurfaceRegularLocus e hz

end IsReducedSection

end LineCocycle

end ComplexGeometry
