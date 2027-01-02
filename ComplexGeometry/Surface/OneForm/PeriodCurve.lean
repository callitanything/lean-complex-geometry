module

import ComplexGeometry.Manifold.OneForm.Period.PeriodCurve
import ComplexGeometry.Curve.Canonical.OneFormSection
import ComplexGeometry.Manifold.OneForm.Period.Descent
import ComplexGeometry.Manifold.OneForm.Period.CurvePullback
import ComplexGeometry.Surface.OneForm.Wedge
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The genus bound for independent periods on a surface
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
  [IsZLattice ℝ L] [Nonempty J]
  (d : finrank ℂ E = 2) (hP : plurigenus E X 1 = 0) (hi : LinearIndependent ℂ D.forms)

include d hP hi

/-- Vanishing geometric genus forces the independent forms to come from
a curve. The continuous map from that curve to the torus retains all
the original periods in the chosen lattice. -/
theorem exists_period_curve_of_vanishing :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      Fintype.card J ≤ curveGenus C ∧ ∃ A : LatticePrimitives ℂ C L,
        A.periodMap ∘ q = D.periodMap ∧ LinearIndependent ℂ A.forms := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (d.trans (by simp [finrank_prod]))
  obtain ⟨i⟩ := ‹Nonempty J›
  have hz : canonicalPower E X 1 = ⊥ := by
    simpa only [Nat.cast_one] using (plurigenus_eq_zero_iff E X 1).mp hP
  have hc (j : J) : ∀ x v w, (D.forms i).val x v * (D.forms j).val x w =
      (D.forms i).val x w * (D.forms j).val x v := by
    apply (holomorphicOneForms.wedge_eq_zero_iff (finBasisOfFinrankEq ℂ E d) _ _).mp
    have : Subsingleton (canonicalPower E X 1) := by rw [hz]; infer_instance
    exact Subsingleton.elim _ _
  obtain ⟨C,t,c,h,hT,hK,hC,hn,q,hq,hs,ho,hf,r,hr,he⟩ :=
    D.exists_period_curve e (hi.ne_zero i) hc
  obtain ⟨A,hA⟩ := D.exists_curve_primitives hq hs ho hr he
  subst r
  have hj := D.linearIndependent_of_comp A hq he hi
  exact ⟨C,t,c,h,hT,hK,hC,hn,q,hq,hs,ho,hf,holomorphicOneForms.card_le_curveGenus hj,A,he,hj⟩

end ComplexGeometry.LatticePrimitives
