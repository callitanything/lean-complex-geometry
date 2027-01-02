module

public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
public import ComplexGeometry.Surface.OneForm.Wedge
import ComplexGeometry.Curve.Canonical.OneFormSection
import ComplexGeometry.Manifold.OneForm.Period.CurvePullback
import ComplexGeometry.Manifold.OneForm.Period.Descent
import ComplexGeometry.Manifold.OneForm.Period.PeriodCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Factoring the periods when one row of exterior products vanishes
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

/-- It suffices that all products with one chosen member vanish.
No hypothesis on the geometric genus is needed. -/
theorem exists_period_curve_of_wedge_zero (e : Basis (Fin 2) ℂ E)
    (hi : LinearIndependent ℂ D.forms) (i : J)
    (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      Fintype.card J ≤ curveGenus C ∧ ∃ A : LatticePrimitives ℂ C L,
        A.periodMap ∘ q = D.periodMap ∧ LinearIndependent ℂ A.forms := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let u := e.equivFun.trans (LinearEquiv.finTwoArrow ℂ ℂ)
  have hc := fun j ↦ (holomorphicOneForms.wedge_eq_zero_iff e _ _).mp (hz j)
  obtain ⟨C,t,c,h,hT,hK,hC,hn,q,hq,hs,ho,hf,r,hr,he⟩ :=
    D.exists_period_curve u (hi.ne_zero i) hc
  obtain ⟨A,hA⟩ := D.exists_curve_primitives hq hs ho hr he
  subst r
  have hj := D.linearIndependent_of_comp A hq he hi
  exact ⟨C,t,c,h,hT,hK,hC,hn,q,hq,hs,ho,hf,holomorphicOneForms.card_le_curveGenus hj,A,he,hj⟩

end ComplexGeometry.LatticePrimitives
