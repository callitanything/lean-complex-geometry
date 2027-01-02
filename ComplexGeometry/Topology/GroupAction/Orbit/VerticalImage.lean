module

import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Algebra.Order.Algebra

/-!
# A vertical line cannot cover a quotient respecting the projection
-/

public section

open Function TopologicalSpace

namespace ComplexGeometry

theorem not_surjective_vertical {Y G : Type*} [TopologicalSpace Y] [Group G]
    [MulAction G (ℂ × ℂ)] {p : ℂ × ℂ → Y}
    (hp : IsQuotientCoveringMap p G)
    (h : ∀ (g : G) (z w : ℂ), (g • (z, w)).1 = (g • (z, (0 : ℂ))).1)
    (b : ℂ) : ¬ Surjective (fun w : ℂ ↦ p (b, w)) := by
  intro hs
  let S := p ⁻¹' {p (b, 0)}
  have hc : IsCoveringMap p := hp.isCoveringMap
  have : DiscreteTopology S := (hc (p (b, 0))).discreteTopology_fiber
  have : Countable S := separableSpace_iff_countable.mp inferInstance
  have he : Surjective (fun x : S ↦ x.val.1) := by
    intro z
    obtain ⟨w, hw⟩ := hs (p (z, 0))
    obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient hp (b, w) (z, 0) hw
    exact ⟨⟨g • (b, (0 : ℂ)), hp.map_smul g⟩,
      (h g b w).symm.trans (congrArg Prod.fst hg)⟩
  have := he.countable
  exact not_countable (α := ℝ) Complex.ofReal_injective.countable

end ComplexGeometry
