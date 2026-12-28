module

public import ComplexGeometry.LineBundle.Morphism.DivisibilityOn
public import ComplexGeometry.Divisor.Residual.ResidualSection

/-!
# Restricting a residual section to an open

Every open containing the entire zero locus of the parameter still
sees the maximality condition. On opens disjoint from that locus the
residual section is a frame.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}

theorem IsResidual.ne_zero (h : IsResidual T u) {x : M} (hx : T x ≠ 0) :
    u.val x ≠ 0 := by
  obtain ⟨n, a, ha⟩ := h.bounded
  intro hz
  have he := congrFun (congrArg Subtype.val ha) x
  simp only [Hom.mapSections_apply, scalarSection_apply] at he
  exact (pow_ne_zero n hx) (by simpa [hz] using he.symm)

theorem IsResidual.toOpen (h : IsResidual T u) (hd : Dense {x | T x ≠ 0})
    {U : Opens M} (hU : ∀ x, T x = 0 → x ∈ U) :
    IsResidual (holomorphicPullback (contMDiff_subtypeVal (U := U)) T) (L.toOpen U u) := by
  constructor
  · obtain ⟨n, hn⟩ := h.bounded
    refine ⟨n, ?_⟩
    have hh := hn.pullback (contMDiff_subtypeVal (U := U))
    exact hh
  · intro hh
    apply h.maximal
    apply dividesSection_of_open hd hU
    exact hh

end ComplexGeometry.LineCocycle
