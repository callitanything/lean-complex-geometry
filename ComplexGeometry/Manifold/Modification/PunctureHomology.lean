module

import ComplexGeometry.Topology.Period.Extension.ThinPeriod
import ComplexGeometry.Manifold.Covering.Basic
import ComplexGeometry.AnalyticSet.AnalyticLoci
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
public import ComplexGeometry.Topology.Period.Extension.SimpleTrace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComplexGeometry.Topology.Connectedness.TraceConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# First homology after deleting isolated points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {U : Opens X}

theorem simplyConnectedTrace_of_discrete (d : 2 ≤ finrank ℂ E)
    (h : IsDiscrete (U : Set X)ᶜ) : HasSimplyConnectedTrace (U : Set X) := by
  let := FiniteDimensional.trans ℝ ℂ E
  have hd : 3 ≤ finrank ℝ E := by
    rw [← finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    omega
  suffices ht : IsSubmanifoldComplement E Unit U from ht.simplyConnectedTrace hd
  intro x hx
  obtain ⟨V,hV,hVeq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp h x hx
  have hv : x ∈ V ∩ (U : Set X)ᶜ := by rw [hVeq]; exact mem_singleton x
  let e := (chartAt E x).transHomeomorph
    ((Homeomorph.subRight (chartAt E x x)).trans (Homeomorph.prodUnique E Unit).symm)
  refine ⟨e.restrOpen V hV, ⟨mem_chart_source E x,hv.1⟩,?_⟩
  intro y hy
  change y ∈ U ↔ chartAt E x y - chartAt E x x ≠ 0
  rw [sub_ne_zero]
  refine ⟨fun hu he ↦ hx (((chartAt E x).injOn hy.1 (mem_chart_source E x) he) ▸ hu),?_⟩
  intro he
  by_contra hn
  have hy' : y ∈ V ∩ (U : Set X)ᶜ := ⟨hy.2,hn⟩
  rw [hVeq,mem_singleton_iff] at hy'
  exact he (congrArg _ hy')

variable [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]

/-- Extend the identity character with coefficients in the integral
homology of the complement. This also controls torsion. -/
theorem bijective_firstHomology_map_of_discrete (d : 2 ≤ finrank ℂ E)
    (h : IsDiscrete (U : Set X)ᶜ) :
    Bijective (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let := ChartedSpace.locallyPathConnectedSpace E U
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have ht := simplyConnectedTrace_of_discrete d h
  have hc := ht.connected U.isOpen
  let := hc.pathConnected
  have hp := hasPeriodPotential_of_real_model E (AddMonoidHom.id (FirstHomology U))
  obtain ⟨L,_,he⟩ := hp.exists_extension hc (ht.locallyZero U.isOpen hp)
  refine ⟨fun a b hab ↦ ?_,?_⟩
  · have ha := DFunLike.congr_fun he a
    have hb := DFunLike.congr_fun he b
    exact ha.symm.trans ((congrArg L hab).trans hb)
  · have hs : IsAnalyticSubset E (U : Set X)ᶜ :=
      isAnalyticSubset_of_closed_discrete U.isOpen.isClosed_compl h
    exact hs.surjective_firstHomology_map (Set.nonempty_coe_sort.mp inferInstance)

end ComplexGeometry
