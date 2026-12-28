module

public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantPairClass

/-!
# The holomorphic image of a pair of integral classes
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

theorem constantHolomorphicClass_coeff {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    (k : P →ₗ[ℤ] Q) (a : Q →+ ℂ) (n : ℕ) (x : Hs (GX (TopCat.of X) P) n) :
    constantHolomorphicClass E X (a.comp k.toAddMonoidHom) n x =
      constantHolomorphicClass E X a n (Sheaf.H.map (coefficient (TopCat.of X) k) n x) := by
  change Sheaf.H.map (constantToHolomorphic E X (a.comp k.toAddMonoidHom)) n x = _
  rw [← constantToHolomorphic_comp, Sheaf.H.map_comp_apply]
  rfl

theorem constantHolomorphicClass_periodEmbedding (τ : ℂ) (n : ℕ)
    (x y : Hs (GX (TopCat.of X) ℤ) n) :
    constantHolomorphicClass E X (periodEmbedding τ) n (constantPairClass x y) =
      integralHolomorphicClass E X n y - τ • integralHolomorphicClass E X n x := by
  change constantHolomorphicClass E X
    (((Int.castRingHom ℂ).toAddMonoidHom.comp (AddMonoidHom.snd ℤ ℤ)) -
      τ • ((Int.castRingHom ℂ).toAddMonoidHom.comp (AddMonoidHom.fst ℤ ℤ))) n
      (constantPairClass x y) = _
  rw [constantHolomorphicClass_sub, constantHolomorphicClass_smul]
  change constantHolomorphicClass E X
      ((Int.castRingHom ℂ).toAddMonoidHom.comp (LinearMap.snd ℤ ℤ ℤ).toAddMonoidHom) n
        (constantPairClass x y) - τ • constantHolomorphicClass E X
      ((Int.castRingHom ℂ).toAddMonoidHom.comp (LinearMap.fst ℤ ℤ ℤ).toAddMonoidHom) n
        (constantPairClass x y) = _
  rw [constantHolomorphicClass_coeff, constantHolomorphicClass_coeff,
    constantPairClass_snd, constantPairClass_fst]

end ComplexGeometry
