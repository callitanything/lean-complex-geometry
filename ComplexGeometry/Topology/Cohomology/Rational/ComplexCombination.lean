module

public import ANNS.ChapterI.IntegralOrdinaryCoefficientMaps
public import ANNS.ChapterII.SingularEdgeCover
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# Complex linear combinations of rational singular cocycles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate

variable {X I : Type} [TopologicalSpace X] [Fintype I]

/-- Change of coefficients by a single complex weight. -/
def complexWeight (c : ℂ) : ℚ →ₗ[ℤ] ℂ :=
  (LinearMap.toSpanSingleton ℚ ℂ c).restrictScalars ℤ

theorem complexWeight_apply (c : ℂ) (q : ℚ) : complexWeight c q = q * c := by
  change q • c = _
  rw [Rat.smul_def]

variable {n : ℕ} (a : I → SC (G := ℚ) (singularSet X) n) (z : I → ℂ)

/-- Weighted sum on integral singular simplices. -/
def complexCombination : SC (G := ℂ) (singularSet X) n :=
  ∑ i, (⟨coefficientMap _ (complexWeight (z i)) n (a i).val, by
    change differential (singularSet X) ℂ n (coefficientMap _ (complexWeight (z i)) n (a i).val) = 0
    rw [← coefficientMap_d, show differential (singularSet X) ℚ n (a i).val = 0 from (a i).property,
      map_zero]⟩ : SC (G := ℂ) (singularSet X) n)

theorem complexCombination_apply (s : (singularSet X) _⦋n⦌) :
    (complexCombination a z).val s = ∑ i, ((a i).val s : ℂ) * z i := by
  unfold complexCombination
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ complexWeight_apply _ _

theorem ordinaryClass_complexCombination :
    ordinaryClass (TopCat.of X) ℂ n (complexCombination a z) =
      ∑ i, ordinaryCoefficientMap (singularSet X) (complexWeight (z i)) n
        (ordinaryClass (TopCat.of X) ℚ n (a i)) := by
  unfold ordinaryClass complexCombination
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ordinaryCohomologyEquiv_coefficient (singularSet X)
    (complexWeight (z i)) n (scClass ℚ (singularSet X) n (a i))

end ComplexGeometry.Singular
