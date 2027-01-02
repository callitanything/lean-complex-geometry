module

import ComplexGeometry.Surface.OneForm.PeriodCurve
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic

/-!
# A curve of genus at least the irregularity from full periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- A compact connected surface of geometric genus zero and positive
irregularity with full periods maps openly onto a compact curve of
genus at least the irregularity, with connected fibers. -/
theorem exists_curve_of_full_periods_of_plurigenus_one_eq_zero
    (d : finrank ℂ E = 2) (hP : plurigenus E X 1 = 0)
    {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q) (hpos : 0 < q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      q ≤ curveGenus C := by
  obtain ⟨b,U,g,α,hU,hg,hl,ha,hi⟩ := exists_independent_period_lifts hq hb
  let D : LatticePrimitives E X (Submodule.span ℤ (range b)) := ⟨U,hU,g,α,hg,hl,ha⟩
  have : Nonempty (Fin q) := ⟨⟨0,hpos⟩⟩
  obtain ⟨C,t,c,h,hT,hK,hC,hn,p,hp,hs,ho,hf,hlow,_⟩ :=
    D.exists_period_curve_of_vanishing d hP hi
  exact ⟨C,t,c,h,hT,hK,hC,hn,p,hp,hs,ho,hf,by simpa only [Fintype.card_fin] using hlow⟩

end ComplexGeometry
