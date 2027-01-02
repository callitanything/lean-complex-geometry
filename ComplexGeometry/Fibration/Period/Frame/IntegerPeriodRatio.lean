module

import ComplexGeometry.Algebra.AbelianGroup.IndependentPair
import ComplexGeometry.Sheaf.Comparison.Real.IrrationalPeriods
import ComplexGeometry.Topology.Cohomology.Integral.IntegralPeriodInjection
import ComplexGeometry.Sheaf.Comparison.Real.RealHolomorphic
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Non-real ratio for the holomorphic images of an integral basis
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  [PreconnectedSpace M]

variable {M}

theorem IsIntegerBasisPair.ne_real_smul_singular
    {g d : SingularCohomology M ℤ 1} (h : IsIntegerBasisPair g d) (c : ℝ) :
    (c : ℂ) • singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1 g ≠
      singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1 d := by
  classical
  by_cases hr : Irrational c
  · intro he
    have hrat : (c : ℂ) • rationalToHolomorphic E M 1
        (Singular.withRationalCoefficients M 1 g) =
        rationalToHolomorphic E M 1 (Singular.withRationalCoefficients M 1 d) := by
      simpa only [rationalToHolomorphic_integral] using he
    have hz := (eq_zero_of_irrational_smul_rationalToHolomorphic E hr hrat).1
    have hg : g = 0 := (Singular.injective_withRationalCoefficients_one M) (by simpa using hz)
    exact h.left_ne_zero hg
  · obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hr
    simpa only [Complex.ofReal_ratCast] using
      h.ne_rat_smul (singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1)
        (injective_integralToHolomorphic_one E M) q

theorem IsIntegerBasisPair.ne_real_smul_holomorphic
    {g d : Hs (GX (TopCat.of M) ℤ) 1} (h : IsIntegerBasisPair g d) (c : ℝ) :
    (c : ℂ) • (show holomorphicCohomology E M 1 from
      Sheaf.H.map (constantToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom) 1 g) ≠
      (show holomorphicCohomology E M 1 from
        Sheaf.H.map (constantToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom) 1 d) := by
  let e := SingularEdge.sheaf (X := TopCat.of M) (locallyContractible_of_real_model E M) ℤ 1
  have hh : IsIntegerBasisPair (e g) (e d) :=
    (IsIntegerBasisPair.map_iff e.toAddMonoidHom e.bijective).2 h
  have hn := hh.ne_real_smul_singular E c
  change (c : ℂ) • (show holomorphicCohomology E M 1 from
      Sheaf.H.map (constantToHolomorphic E M
        (Int.castRingHom ℂ).toAddMonoidHom) 1 (e.symm (e g))) ≠
      (show holomorphicCohomology E M 1 from
        Sheaf.H.map (constantToHolomorphic E M
          (Int.castRingHom ℂ).toAddMonoidHom) 1 (e.symm (e d))) at hn
  simpa only [AddEquiv.symm_apply_apply] using hn

end ComplexGeometry
