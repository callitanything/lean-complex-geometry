module

import ComplexGeometry.Sheaf.Period.Primitive.HolomorphicCoboundary
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import ComplexGeometry.Manifold.Chart.ChartFunctions
import ComplexGeometry.Sheaf.Function.HolomorphicValues
import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveEvaluation

/-!
# Vanishing on a prescribed cover in degree one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {P : Type} [AddCommGroup P] {ι : Type} {U : ι → Opens X}
  [IsManifold 𝓘(ℂ,E) ∞ X]

set_option backward.isDefEq.respectTransparency false in
/-- Use the same locally constant cocycle for every coefficient homomorphism.
The local functions are extended arbitrarily outside their respective opens. -/
theorem constantHolomorphicClass_eq_zero_iff_primitive (k : P →+ ℂ)
    (hu : iSup U = ⊤) (z : A (GX (TopCat.of X) P) U 1)
    (hz : d (GX (TopCat.of X) P) U 1 z = 0) :
    constantHolomorphicClass E X k 1 (kappa (GX (TopCat.of X) P) 1 hu (cl z hz)) = 0 ↔
      ∃ g : ι → X → ℂ, (∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) x) ∧
        ∀ i j x, x ∈ U i → x ∈ U j → k (Transition.value z i j x) = g j x - g i x := by
  let φ := constantToHolomorphic E X k
  let F := holomorphicAdditiveSheaf E X
  have hclosed : d F U 1 (cm U φ 1 z) = 0 := by rw [d_cm, hz, map_zero]
  have eq : constantHolomorphicClass E X k 1 (kappa (GX (TopCat.of X) P) 1 hu (cl z hz)) =
      kappa F 1 hu (cl (cm U φ 1 z) hclosed) := by rw [← cl_cm, kappa_natural]; rfl
  rw [eq, map_eq_zero_iff _ (degree_one_inj F hu), cl_zero_iff]
  constructor
  · rintro ⟨u, he⟩
    choose g hg hd using fun i ↦ exists_local_representative
      (show HolomorphicFunction E (U i) from point F.obj U u i le_rfl)
    refine ⟨g, hd, fun i j x hi hj ↦ ?_⟩
    let V := U i ⊓ U j
    have hx : x ∈ V := ⟨hi, hj⟩
    rw [Transition.value_edge z i j inf_le_left inf_le_right ⟨x, hx⟩,
      show g j x = _ from hg j ⟨x, hj⟩, show g i x = _ from hg i ⟨x, hi⟩]
    exact ((holomorphicValues_extends E X k).primitive_sub he V i j
      inf_le_left inf_le_right ⟨x, hx⟩).symm
  · rintro ⟨g, hg, he⟩
    exact exists_holomorphic_coboundary k z g hg he

end ComplexGeometry
