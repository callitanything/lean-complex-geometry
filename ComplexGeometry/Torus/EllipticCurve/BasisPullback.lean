module

import ComplexGeometry.Topology.Cohomology.Rational.RationalBasisPullback
import ComplexGeometry.Torus.EllipticCurve.Cohomology
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductConstant
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import Mathlib.Algebra.Module.ZLattice.Basic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import ComplexGeometry.Torus.Basic

/-!
# Restriction of two elliptic classes determining a rational isomorphism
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

variable {X F : Type} [TopologicalSpace X] [TopologicalSpace F] [T2Space F] [ParacompactSpace F]
  [Module.Finite ℤ (IntegralHomology F 1)] (hF : LocallyContractibleSpace F)
  {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  (f : C(X, AddAction.orbitRel.Quotient L ℂ)) (i : C(F, X))

include hF in
theorem bijective_rationalPullback_elliptic_of_basis_multiples
    {g d : Hs (GX (TopCat.of F) ℤ) 1}
    (h : IsIntegerBasisPair g d) {n : ℕ} (hn : 0 < n)
    (a b : Hs (GX (TopCat.of (AddAction.orbitRel.Quotient L ℂ)) ℤ) 1)
    (hx : BaseMap.pullConstant (TopCat.ofHom i) ℤ 1
      (BaseMap.pullConstant (TopCat.ofHom f) ℤ 1 a) = n • g)
    (hy : BaseMap.pullConstant (TopCat.ofHom i) ℤ 1
      (BaseMap.pullConstant (TopCat.ofHom f) ℤ 1 b) = n • d) :
    Function.Bijective (RationalCohomology.pullback (f.comp i) 1) := by
  let : CompactSpace (AddAction.orbitRel.Quotient L ℂ) := compactSpace_complexTorus L
  let : StronglyLocallyContractibleSpace (AddAction.orbitRel.Quotient L ℂ) :=
    stronglyLocallyContractible_of_real_model ℂ _
  let : FiniteDimensional ℚ (RationalCohomology (AddAction.orbitRel.Quotient L ℂ) 1) :=
    finiteDimensional_rationalCohomology_ellipticCurve L 1
  apply bijective_rationalPullback_of_basis_multiples hF
    (StronglyLocallyContractibleSpace.locallyContractible (X := AddAction.orbitRel.Quotient L ℂ)) (f.comp i)
    (le_of_eq (finrank_rationalCohomology_ellipticCurve L)) h hn a b
  · exact (pullConstant_comp ℤ f i a).trans hx
  · exact (pullConstant_comp ℤ f i b).trans hy

end ComplexGeometry
