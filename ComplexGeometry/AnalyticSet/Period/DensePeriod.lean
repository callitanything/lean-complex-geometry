module

import ComplexGeometry.AnalyticSet.Hypersurface.ChartDensity
import ComplexGeometry.AnalyticSet.Period.DisplacedPeriod
import ComplexGeometry.AnalyticSet.Period.DiscCriterion
public import ComplexGeometry.AnalyticSet.Period.AnalyticExtension
public import ComplexGeometry.Topology.Period.Path.LocalPeriodTest
import ComplexGeometry.Manifold.Covering.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Extending periods through a hypersurface using its dense part

A character extends as soon as it vanishes on all sufficiently small
loops near a relatively dense subset of the hypersurface. The proof
moves a chart disk while keeping its boundary in the complement.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} {R : Type*} [AddCommGroup R]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {V : Opens M} {L : FirstHomology V →+ R}

namespace IsAnalyticComplement

variable (h : IsAnalyticComplement E ℂ V)
  (hd : (V : Set M)ᶜ ⊆ closure ((V : Set M)ᶜ ∩ {x | LocallyZeroPeriodAt (V : Set M) L x}))

include h hd

theorem zeroOnChartDiscs_of_dense (hp : HasPeriodPotential L) : ZeroOnChartDiscs E L := by
  intro p x hx hn v j hj htarget he b loop
  let e := chartAt E p
  let D : Set M := {z | LocallyZeroPeriodAt (V : Set M) L z}
  let G : Set E := e.target ∩ e.symm ⁻¹' D
  have hGo : IsOpen G := e.symm.isOpen_inter_preimage (isOpen_locallyZeroPeriodAt _ _)
  obtain ⟨g, hg, hge⟩ := h.equation_in_chart hx hn
  have hzero : L (UpperDisc.meridian j) = 0 := by
    apply hp.zero_on_displaced_disk (e.open_target.mem_nhds hx) e.continuousOn_symm hg hge hGo
      (closure_equation_in_chart hx hge hd) _ j he
    intro y hy
    exact hy.2
  obtain ⟨n, hn⟩ := UpperDisc.exists_zsmul_meridian j b loop
  rw [hn, map_zsmul, hzero, smul_zero]

theorem existsUnique_period_of_dense [PreconnectedSpace M] (hn : (V : Set M).Nonempty) :
    ∃! K : FirstHomology M →+ R,
      K.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))) = L := by
  let : ConnectedSpace M := ⟨hn.to_subtype.map Subtype.val⟩
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let := h.pathConnected hn
  let : LocallyPathConnectedSpace V := V.isOpen.locallyPathConnectedSpace
  apply h.existsUnique_period_of_chartDiscs hn
  exact h.zeroOnChartDiscs_of_dense hd (hasPeriodPotential_of_real_model E L)

end IsAnalyticComplement

end ComplexGeometry
