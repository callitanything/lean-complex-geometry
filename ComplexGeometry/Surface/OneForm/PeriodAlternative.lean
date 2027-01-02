module

import ComplexGeometry.Surface.OneForm.ZeroCombination
import ComplexGeometry.Surface.OneForm.PeriodWedgeCurve
import ComplexGeometry.Curve.Topology.GenusBound
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.OneForm.Wedge

/-!
# A period curve or a period combination vanishing at a point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LatticePrimitives

open Module

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [IsZLattice ℝ L]
  (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms) (i : J)

include hi in
/-- With as many independent forms as the irregularity, the genus bound
is sharp in the curve case. In the other case the coefficients are
constant, so local primitives can be combined on the original cover. -/
theorem curve_or_zero_combination
    (hq : finrank ℂ (holomorphicCohomology E X 1) = Fintype.card J)
    (hK : ¬ ((canonicalLine E X).power 1).IsTrivial) :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      curveGenus C = Fintype.card J ∧ ∃ A : LatticePrimitives ℂ C L,
        A.periodMap ∘ q = D.periodMap ∧ LinearIndependent ℂ A.forms) ∨
    ∃ (j : J) (a b : ℂ) (γ : holomorphicOneForms E X),
        (∃ x, (a • D.forms i + b • D.forms j).val x = 0) ∧
        holomorphicOneForms.wedge e (a • D.forms i + b • D.forms j) γ ≠ 0 := by
  by_cases hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0
  · obtain ⟨C,t,c,h,hT,hK',hC,hn,q,hq',hs,ho,hf,hl,hA⟩ :=
      D.exists_period_curve_of_wedge_zero e hi i hz
    have hu := curveGenus_le_irregularity hq' hs (fun c _ ↦ (hf c).isPreconnected)
    exact Or.inl ⟨C,t,c,h,hT,hK',hC,hn,q,hq',hs,ho,hf,le_antisymm (hu.trans hq.le) hl,hA⟩
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  exact Or.inr ⟨j,holomorphicOneForms.exists_zero_combination e hj hK⟩

end ComplexGeometry.LatticePrimitives
