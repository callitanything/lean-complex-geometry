module

public import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.Index

/-!
# Compact sets of representatives for discrete group actions
-/

public section

open Set Function Topology

namespace ComplexGeometry

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [MulAction G X]

/-- A subgroup admitting a compact set of representatives on a single
orbit of a properly discontinuous action has finite index. -/
theorem finiteIndex_of_compact_orbit_representatives [ProperlyDiscontinuousSMul G X]
    (H : Subgroup G) (x : X) {K : Set X} (hK : IsCompact K)
    (h : ∀ a : G, ∃ g ∈ H, g • (a • x) ∈ K) : H.FiniteIndex := by
  let S := {g : G | ((g • ·) '' ({x} : Set X) ∩ K).Nonempty}
  have hS : S.Finite := finite_disjoint_inter_image isCompact_singleton hK
  have hs : SurjOn (fun g : G ↦ (↑(g⁻¹) : G ⧸ H)) S univ := by
    rintro b _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨g, hg, hm⟩ := h a⁻¹
    refine ⟨g * a⁻¹, ⟨_, ⟨x, rfl, rfl⟩, by simpa only [mul_smul] using hm⟩, ?_⟩
    apply QuotientGroup.eq.mpr
    simpa only [inv_inv, inv_mul_cancel_right] using hg
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Set.finite_univ_iff.mp (Set.Finite.of_surjOn _ hs hS))

/-- Every fiber of a quotient covering is in bijection with its group. -/
theorem card_fiber_quotient_covering {p : X → Y} (hp : IsQuotientCoveringMap p G) (y : Y) :
    Nat.card {x // p x = y} = Nat.card G := by
  obtain ⟨x, hx⟩ := hp.surjective y
  exact Nat.card_congr (hp.fiberEquivGroup (x := y) ⟨x, hx⟩)

theorem infinite_group_of_noncompact_quotient_covering [T2Space X] [NoncompactSpace X]
    [CompactSpace Y] {p : X → Y} (hp : IsQuotientCoveringMap p G) : Infinite G := by
  by_contra! hf
  have h := compactSpace_of_constant_card hp.isLocalHomeomorph
    (Nat.card_pos (α := G)) (card_fiber_quotient_covering hp)
  exact (NoncompactSpace.noncompact_univ (X := X)) isCompact_univ

end ComplexGeometry
