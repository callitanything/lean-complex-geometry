module

public import ComplexGeometry.Topology.Cohomology.Cech.RationalCharacter
public import ComplexGeometry.Sheaf.Period.Rational.LatticeClass
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
import ComplexGeometry.Sheaf.Period.EllipticCurve.PeriodPairClass

/-!
# The holomorphic class of a rational character of an integral tuple
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {J ι : Type} [Fintype J] [DecidableEq J] {U : ι → Opens X}

theorem rationalCechClass_character (hu : iSup U = ⊤)
    {t : A (GX (TopCat.of X) (J → ℤ)) U 1}
    (ht : d (GX (TopCat.of X) (J → ℤ)) U 1 t = 0)
    {u : J → Hs (GX (TopCat.of X) ℤ) 1}
    (he : kappa (GX (TopCat.of X) (J → ℤ)) 1 hu (cl t ht) = integralTupleClass u)
    (x : (J → ℤ) →+ ℚ) :
    rationalCechClass E hu (characterCochain x t) (characterCochain_closed x ht) =
      ∑ i, (x (Pi.single i 1) : ℝ) • integralHolomorphicClass E X 1 (u i) := by
  unfold rationalCechClass characterCochain
  rw [← cl_cm _ t ht,kappa_natural,he,← constantHolomorphicClass_coeff,constantHolomorphicClass_tuple]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  change (x (Pi.single i 1) : ℂ) • integralHolomorphicClass E X 1 (u i) =
    ((x (Pi.single i 1) : ℝ) : ℂ) • integralHolomorphicClass E X 1 (u i)
  rw [Complex.ofReal_ratCast]

end ComplexGeometry
