module

import ComplexGeometry.Surface.Elliptic.LocalProduct.ProductCharts
import ComplexGeometry.Surface.Elliptic.LocalProduct.SubmersionCriterion
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberEquality

/-!
# Local triviality without multiple fibers in the equality case
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hχ : structureEulerChar E X = 0)
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] {q : B → C}
  (hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hi : Injective q)

include f hm

include hq hi in
theorem exists_ellipticBundle_comp_of_submersion (hs : Surjective q)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) (q ∘ p) := by
  obtain ⟨L,hL,hl,h⟩ := f.exists_regular_productCharts_comp hm
    (f.euler_eq_zero_of_submersion hm hd) hq hi
  refine ⟨L,hL,hl,hq.contMDiff.comp f.holomorphic,hs.comp f.surjective,?_⟩
  intro c
  obtain ⟨b,rfl⟩ := hs c
  exact h b (fun x _ ↦ hd x)

theorem exists_ellipticBundle_of_submersion
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  f.exists_ellipticBundle_comp_of_submersion hm (q := id)
    (Diffeomorph.refl 𝓘(ℂ) B ∞).isLocalDiffeomorph injective_id surjective_id hd

include hχ in
/-- Local triviality for the given projection, with the same quotient at
every point of the base. -/
theorem exists_ellipticBundle_of_euler_eq_zero [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
    (h : ∀ b, fiberMultiplicity f.holomorphic f.surjective b = 1) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  f.exists_ellipticBundle_of_submersion hm (f.submersion_of_euler_eq_zero hm hχ h)

end ComplexGeometry.IsEllipticFibration
