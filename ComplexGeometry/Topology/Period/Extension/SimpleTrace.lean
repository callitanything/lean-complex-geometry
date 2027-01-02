module

public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Topology.Period.Cocycle.PeriodBoundary
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Periods across a set whose local complement is simply connected
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- A basis condition only at the omitted points. -/
def HasSimplyConnectedTrace (U : Set X) : Prop :=
  ∀ x ∉ U, ∀ V ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
    SimplyConnectedSpace ((Subtype.val : U → X) ⁻¹' W)

theorem period_zero_of_simplyConnected {V : Set X} [SimplyConnectedSpace V]
    (L : FirstHomology X →+ R) (x : X) (γ : Path x x) (hγ : ∀ s, γ s ∈ V) :
    L (hurewicz x (.of (.mk γ))).toAdd = 0 := by
  have hx : x ∈ V := γ.source ▸ hγ 0
  let y : V := ⟨x, hx⟩
  let δ : Path y y :=
    { toFun := fun t ↦ ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let j : C(V, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hh := (SimplyConnectedSpace.paths_homotopic δ (Path.refl y)).map j
  have he : γ.Homotopic (Path.refl x) := hh
  have ht : (FundamentalGroup.fromPath (.mk γ)) = 1 :=
    congrArg FundamentalGroup.fromPath (show Path.Homotopic.Quotient.mk γ = .refl x
      from Quotient.sound he)
  change L (hurewicz x (FundamentalGroup.fromPath (.mk γ))).toAdd = 0
  rw [ht, map_one]
  exact map_zero _

namespace HasSimplyConnectedTrace

variable (ht : HasSimplyConnectedTrace U) (ho : IsOpen U)
include ht ho

theorem connected [LocallyPathConnectedSpace U] : HasConnectedTrace U := by
  apply hasConnectedTrace_of_complement ho
  intro x hx V hv
  obtain ⟨W, hw, hxw, hsub, hc⟩ := ht x hx V hv
  exact ⟨W, hw, hxw, hsub, isPathConnected_iff_pathConnectedSpace.mpr inferInstance⟩

theorem locallyZero {L : FirstHomology U →+ R} (h : HasPeriodPotential L) :
    LocallyZeroPeriod U L := by
  apply h.locallyZero_of_complement ho
  intro x hx
  obtain ⟨W, hw, hxw, _, hc⟩ := ht x hx univ univ_mem
  exact ⟨W, hw.mem_nhds hxw, period_zero_of_simplyConnected
    (V := (Subtype.val : U → X) ⁻¹' W) L⟩

theorem extendsPeriods [PathConnectedSpace X] [LocallyPathConnectedSpace U] :
    ExtendsPeriods (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) :=
  fun _ h ↦ h.exists_extension (ht.connected ho) (ht.locallyZero ho h)

end HasSimplyConnectedTrace

end ComplexGeometry
