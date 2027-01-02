module

import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticPeriods
import ComplexGeometry.Torus.EllipticCurve.BasisPullback
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# A single holomorphic map realizing rational isomorphisms on all restrictions carrying a basis
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X]

theorem exists_ellipticMap_of_periodClasses {τ : ℂ} (hτ : 0 < τ.im)
    (x y : Hs (GX (TopCat.of X) ℤ) 1)
    (hxy : τ • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y) :
    let T := AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ
    ∃ (f : X → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f),
      ∀ (F : Type) [TopologicalSpace F] [T2Space F] [ParacompactSpace F]
        [Module.Finite ℤ (IntegralHomology F 1)] (_ : LocallyContractibleSpace F) (i : C(F, X))
        (g d : Hs (GX (TopCat.of F) ℤ) 1), IsIntegerBasisPair g d →
        ∀ n : ℕ, 0 < n →
        BaseMap.pullConstant (TopCat.ofHom i) ℤ 1 x = n • g →
        BaseMap.pullConstant (TopCat.ofHom i) ℤ 1 y = n • d →
        Function.Bijective (RationalCohomology.pullback
          ((⟨f, hf.continuous⟩ : C(X, T)).comp i) 1) := by
  obtain ⟨a, b, hclasses⟩ := exists_ellipticPeriodClasses (X := X) (E := E) hτ
  obtain ⟨f, hf, hfa, hfb⟩ := hclasses x y hxy
  refine ⟨f, hf, ?_⟩
  intro F _ _ _ _ hF i g d h n hn hg hd
  apply bijective_rationalPullback_elliptic_of_basis_multiples hF ⟨f, hf.continuous⟩ i h hn a b
  · simpa only [hfa] using hg
  · simpa only [hfb] using hd

end ComplexGeometry
