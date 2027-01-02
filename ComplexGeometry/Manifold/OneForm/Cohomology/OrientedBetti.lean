module

import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# Betti numbers of closed oriented manifolds in complementary degrees

Integral homology in degree `p` has the rank of de Rham cohomology in degree
`p`. On a closed oriented manifold the latter has the dimension of real
homology in the complementary degree.
-/

@[expose] public noncomputable section

open Module IsManifold CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]

/-- The rank of integral homology is the dimension of real homology in the
complementary degree. The manifold need not be connected. -/
theorem finrank_integralHomology_eq_finrank_realHomology {n : ℕ}
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ,E) M (Fin (n + 1))) (hn : finrank ℝ E = n + 1)
    {p q : ℕ} (h : p + q = n + 1) :
    finrank ℤ (IntegralHomology M p) =
      finrank ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj (ModuleCat.of ℝ ℝ)).obj
        (TopCat.of M)) :=
  (finrank_deRhamCohomology E M p).symm.trans
    (o.finrank_deRhamCohomology_eq_finrank_singularHomology hn h)

end ComplexGeometry
