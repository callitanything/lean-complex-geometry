module

public import ComplexGeometry.Surface.Inoue.ExpandingCover
import ComplexGeometry.Topology.Covering.Quotient.IntermediateGroup
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Passing to a finite cover of an expanding quotient
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem quotient_covering_map_subtype {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [ContinuousConstSMul G X] {p : X → Y}
    {H : Subgroup G} {K : Subgroup H} (hp : IsQuotientCoveringMap p K) :
    IsQuotientCoveringMap p (K.map H.subtype) where
  toIsQuotientMap := hp.toIsQuotientMap
  continuous_const_smul g := continuous_const_smul (g : G)
  apply_eq_iff_mem_orbit := by
    intro x y
    rw [hp.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨⟨_, ⟨_, l.property, rfl⟩⟩, rfl⟩
    rintro ⟨⟨_, l, hl, rfl⟩, rfl⟩
    exact ⟨⟨l, hl⟩, rfl⟩
  disjoint x := by
    obtain ⟨U, hU, hu⟩ := hp.disjoint x
    refine ⟨U, hU, ?_⟩
    rintro ⟨_, l, hl, rfl⟩ hm
    exact Subtype.ext (congrArg (fun g : K ↦ (g.val : G)) (hu ⟨l, hl⟩ hm))

namespace HasExpandingCover

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace F X] [PathConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace E Y] {π : X → Y} (h : HasExpandingCover E Y)

include h

theorem of_finiteCovering (hd : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ π)
    (hc : IsCoveringMap π) (hf : ∀ y, Finite {x // π x = y}) : HasExpandingCover F X := by
  obtain ⟨H, p, hg, hp, hπ⟩ := h
  obtain ⟨q, K, hK, hq, he, _⟩ := exists_subgroup_quotient_lift hp hc hf
  exact ⟨_, q, hg.of_finiteIndex K, quotient_covering_map_subtype hq,
    isLocalDiffeomorph_of_lift_models hd hπ hq.continuous he⟩

theorem of_compact_cover [CompactSpace X] [T2Space X] [T2Space Y]
    (hd : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ π) : HasExpandingCover F X := by
  have hc := isLocalHomeomorph_iff_isCoveringMap.mp hd.isLocalHomeomorph
  apply h.of_finiteCovering hd hc
  intro y
  have hk : IsCompact (π ⁻¹' {y}) := (isClosed_singleton.preimage hd.contMDiff.continuous).isCompact
  exact (hk.finite ⟨(hc y).1⟩).to_subtype

end HasExpandingCover

end ComplexGeometry
