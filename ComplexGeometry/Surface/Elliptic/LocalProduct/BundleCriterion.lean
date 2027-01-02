module

import ComplexGeometry.Surface.Elliptic.LocalProduct.ProductBundle
import ComplexGeometry.Manifold.FiberBundle.BundleSubmersion
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Surface.Elliptic.LocalProduct.SubmersionCriterion

/-!
# Local triviality of an elliptic fibration characterized by its differential
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

theorem submersion_iff_ellipticBundle :
    (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ↔
      ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
        IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p := by
  refine ⟨f.exists_ellipticBundle_of_submersion hm,?_⟩
  rintro ⟨L,hL,hl,h⟩
  exact h.surjective_mfderiv

theorem ellipticBundle_iff_euler_eq_zero [CompactSpace B] [ConnectedSpace B] [Nontrivial B] :
    (∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
        IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p) ↔
      structureEulerChar E X = 0 ∧ ∀ b, fiberMultiplicity f.holomorphic f.surjective b = 1 :=
  (f.submersion_iff_ellipticBundle hm).symm.trans (f.submersion_iff_euler_eq_zero hm)

end ComplexGeometry.IsEllipticFibration
