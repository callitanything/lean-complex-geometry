module

public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFibreValues
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine

/-!
# The correction divisor on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)

/-- The rational divisor on the base with coefficients given by the geometric
multiplicities of the fibres. -/
def multipleFibreCorrection : Function.locallyFinsupp B ℚ where
  toFun b := 1 - (fibreMultiplicity hp hs b : ℚ)⁻¹
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := by
    intro b _
    refine ⟨univ,univ_mem,(finite_multipleFibreValues hp hs).subset ?_⟩
    rintro c ⟨_,hc⟩
    by_contra hn
    have he := le_antisymm (show fibreMultiplicity hp hs c ≤ 1 from not_lt.mp hn)
      (fibreMultiplicity_pos hp hs c)
    apply hc
    simp [he]

theorem multipleFibreCorrection_apply (b : B) :
    multipleFibreCorrection hp hs b = 1 - (fibreMultiplicity hp hs b : ℚ)⁻¹ := rfl

theorem multipleFibreCorrection_pos_iff (b : B) :
    0 < multipleFibreCorrection hp hs b ↔ b ∈ multipleFibreValues hp hs := by
  have hn : 0 < (fibreMultiplicity hp hs b : ℚ) := by
    exact_mod_cast fibreMultiplicity_pos hp hs b
  rw [multipleFibreCorrection_apply,sub_pos,inv_lt_one₀ hn]
  change _ ↔ 1 < fibreMultiplicity hp hs b
  norm_cast

end ComplexGeometry
