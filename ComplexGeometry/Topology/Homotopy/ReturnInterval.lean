module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The first exit from an open set along a real path
-/

@[expose] public noncomputable section

open Filter Function Set Metric
open scoped NNReal Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X]

/-- To confine the path to an open set, bound its endpoint whenever
it stays in a larger closed set on the preceding time interval. -/
theorem mapsTo_of_closed_prefix {γ : ℝ → X} (hc : Continuous γ)
    {U S : Set X} (hu : IsOpen U) (hs : IsClosed S) (hus : U ⊆ S)
    (h₀ : γ 0 ∈ U)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo γ (Icc 0 t) S → γ t ∈ U) :
    MapsTo γ (Icc 0 1) U := by
  intro t ht
  by_contra hn
  obtain ⟨a,ha,hl⟩ := (isCompact_Icc.inter_right
    (hu.isClosed_compl.preimage hc)).exists_isLeast
      (show (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Uᶜ).Nonempty from ⟨t,ht,hn⟩)
  have hna : 0 ≠ a := by
    rintro rfl
    exact ha.2 h₀
  apply ha.2
  apply h a ha.1
  change Icc (0 : ℝ) a ⊆ γ ⁻¹' S
  rw [← closure_Ico hna]
  apply closure_minimal _ (hs.preimage hc)
  intro u hu'
  apply hus
  by_contra hnu
  exact hu'.2.not_ge (hl ⟨⟨hu'.1,hu'.2.le.trans ha.1.2⟩,hnu⟩)

end ComplexGeometry
