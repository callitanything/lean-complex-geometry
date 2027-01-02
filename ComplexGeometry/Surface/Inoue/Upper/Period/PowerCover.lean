module

public import ComplexGeometry.Surface.Inoue.Upper.Period.PowerSubgroup
public import ComplexGeometry.Surface.Inoue.Upper.Quotient
import ComplexGeometry.Topology.GroupAction.Proper.CompactRepresentatives
import ComplexGeometry.Topology.Covering.Quotient.KernelCover
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The cyclic covering corresponding to a power of an expanding generator
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem quotient_covering_of_map_subtype {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [ContinuousConstSMul G X] {p : X → Y}
    {H : Subgroup G} {K : Subgroup H} (hp : IsQuotientCoveringMap p (K.map H.subtype)) :
    IsQuotientCoveringMap p K where
  toIsQuotientMap := hp.toIsQuotientMap
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    intro x y
    rw [hp.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, l, hl, rfl⟩, rfl⟩
      exact ⟨⟨l, hl⟩, rfl⟩
    rintro ⟨l, rfl⟩
    exact ⟨⟨_, ⟨_, l.property, rfl⟩⟩, rfl⟩
  disjoint x := by
    obtain ⟨U, hU, hu⟩ := hp.disjoint x
    refine ⟨U, hU, ?_⟩
    intro l hm
    let g : K.map H.subtype := ⟨_, ⟨_, l.property, rfl⟩⟩
    exact Subtype.ext (Subtype.ext (congrArg (fun u : K.map H.subtype ↦ u.val) (hu g hm)))

namespace UpperExtension

variable (d e : UpperExtension)
  [ProperlyDiscontinuousSMul e.level InouePlane] [IsCancelSMul e.level InouePlane]

theorem exists_power_cover {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] {p : InouePlane → Y}
    (hp : IsQuotientCoveringMap p d.group)
    (hd : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p)
    {n : ℕ} (hn : 0 < n) (hl : e.level = d.level)
    (ht : e.step = d.step ^ n) :
    ∃ π : e.Surface → Y, π ∘ e.proj = p ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π ∧
      IsQuotientCoveringMap π (deck π) ∧ (∀ y, Nat.card {z // π z = y} = n) ∧
      ∃ f : deck π ≃* Multiplicative (ZMod n), ∀ (g : d.group) (x : InouePlane),
        f.symm (d.residue n g) • e.proj x = e.proj (g • x) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hq : IsQuotientCoveringMap e.proj (d.residue n).ker := by
    apply quotient_covering_of_map_subtype
    rw [← d.power_group n e hl ht]
    exact e.quotient
  obtain ⟨π, he, hc, f, hf⟩ := exists_regular_factor_for_kernel hp (d.residue n)
    (d.residue_surjective n) hq
  refine ⟨π, he, ?_, hc, ?_, f, hf⟩
  · apply isLocalDiffeomorph_of_surjective_chart
      (isLocalDiffeomorph_orbitProjection e.group) e.quotient.surjective
    rw [show π ∘ orbitProjection e.group = _ from he]
    exact hd
  intro y
  rw [card_fiber_quotient_covering hc, Nat.card_congr f.toEquiv,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n),
    Nat.card_eq_fintype_card, ZMod.card]

end UpperExtension

end ComplexGeometry
