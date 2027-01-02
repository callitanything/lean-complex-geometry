module

import ComplexGeometry.Surface.OneForm.PeriodWedgeCurve
import ComplexGeometry.Curve.Topology.GenusBound
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic

/-!
# The genus-one period curve of a surface with irregularity one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- In irregularity one the single exterior product is automatically zero.
The inequality on the first Betti number is needed for the lattice lift. -/
theorem exists_genus_one_map_of_irregularity_one (d : finrank ℂ E = 2)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1) (hb : 2 ≤ firstBettiNumber X) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = 1 := by
  obtain ⟨b,U,g,α,hU,hg,hl,ha,hi⟩ :=
    exists_independent_period_lifts hq (by simpa using hb)
  let D : LatticePrimitives E X (Submodule.span ℤ (range b)) := ⟨U,hU,g,α,hg,hl,ha⟩
  let e := finBasisOfFinrankEq ℂ E d
  have hz (j : Fin 1) :
      holomorphicOneForms.wedge e (D.forms 0) (D.forms j) = 0 := by
    rw [Subsingleton.elim j 0,holomorphicOneForms.wedge_self]
  obtain ⟨C,t,c,hm,hT,hK,hC,hn,p,hp,hs,ho,hf,hg',_⟩ :=
    D.exists_period_curve_of_wedge_zero e hi 0 hz
  have hu := curveGenus_le_irregularity hp hs (fun y _ ↦ (hf y).isPreconnected)
  rw [Fintype.card_fin] at hg'
  exact ⟨C,t,c,hm,hT,hK,hC,hn,p,hp,hs,ho,hf,le_antisymm (hu.trans hq.le) hg'⟩

end ComplexGeometry
