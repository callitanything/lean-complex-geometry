module

import ComplexGeometry.Sheaf.Period.EllipticCurve.PeriodPairClass
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-!
# Combining integral periods in one constant sheaf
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Push each integral class into its own coordinate of a common
coefficient group, before choosing a cover. -/
def integralTupleClass (x : ι → Hs (GX (TopCat.of X) ℤ) n) :
    Hs (GX (TopCat.of X) (ι → ℤ)) n :=
  ∑ i, Sheaf.H.map (coefficient (TopCat.of X)
    (LinearMap.single (R := ℤ) (φ := fun _ : ι ↦ ℤ) i)) n (x i)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]

theorem constantHolomorphicClass_tuple (k : (ι → ℤ) →+ ℂ)
    (x : ι → Hs (GX (TopCat.of X) ℤ) n) :
    constantHolomorphicClass E X k n (integralTupleClass x) =
      ∑ i, k (Pi.single i 1) • integralHolomorphicClass E X n (x i) := by
  rw [integralTupleClass, map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  let j := LinearMap.single (R := ℤ) (φ := fun _ : ι ↦ ℤ) i
  have he : k.comp j.toAddMonoidHom =
      k (Pi.single i 1) • (Int.castRingHom ℂ).toAddMonoidHom := by
    ext
    change k (Pi.single i 1) = k (Pi.single i 1) * (1 : ℤ)
    simp
  rw [← constantHolomorphicClass_coeff, he, constantHolomorphicClass_smul]

end ComplexGeometry
