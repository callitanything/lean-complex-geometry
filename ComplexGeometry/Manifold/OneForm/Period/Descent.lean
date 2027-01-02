module

import ComplexGeometry.Manifold.OneForm.Period.QuotientLift
import ComplexGeometry.Curve.Chart.CurveHolomorphic
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
import ComplexGeometry.Manifold.OneForm.Holomorphic.LatticePrimitive
import ComplexGeometry.Manifold.OneForm.Period.LocalLift

/-!
# Descent of lattice primitives along an open map to a curve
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
  {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [FiniteDimensional ℂ E]
  {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q)
  (hs : Surjective q) (ho : IsOpenMap q)
  {r : C → AddAction.orbitRel.Quotient L (J → ℂ)} (hr : Continuous r) (he : r ∘ q = D.periodMap)

include hq hs ho hr he

/-- The factor on the curve has local holomorphic lifts, including over
critical values of the map from the surface. -/
theorem exists_curve_primitives : ∃ A : LatticePrimitives ℂ C L, A.periodMap = r := by
  choose V v hV hv hvπ _ using exists_quotient_lift hr
  have hg (i : C) (j : J) (z : C) (hz : z ∈ V i) :
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y ↦ v i y j) z := by
    have hh : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y ↦ v i y j) (V i) := by
      apply (contMDiffOn_comp_curve_iff hq ho hs (V i).isOpen).mp
      intro x hx
      have hu : ∀ᶠ y in 𝓝 x, translationProjection L ((v i ∘ q) y) = D.periodMap y := by
        filter_upwards [((V i).isOpen.preimage hq.continuous).mem_nhds hx] with y hy
        exact (hvπ i (q y) hy).trans (congrFun he y)
      exact (D.contMDiffAt_coord ((hv i (q x) hx).comp (hq x).continuousAt) hu j).contMDiffWithinAt
    exact (hh z hz).contMDiffAt ((V i).isOpen.mem_nhds hz)
  have hl (i k z : C) (hi : z ∈ V i) (hk : z ∈ V k) : v k z - v i z ∈ L :=
    (translationProjection_eq_iff L).mp ((hvπ k z hk).trans (hvπ i z hi).symm)
  obtain ⟨α,ha⟩ := exists_differential_of_lattice_lifts hV hg hl
  exact ⟨⟨V,hV,v,α,hg,hl,ha⟩,funext fun y ↦ hvπ y y (hV y)⟩

end ComplexGeometry.LatticePrimitives
