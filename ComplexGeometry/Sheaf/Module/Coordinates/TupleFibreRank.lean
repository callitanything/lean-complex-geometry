module

public import ComplexGeometry.Sheaf.Module.Tuple.TupleFibreBasis
public import ComplexGeometry.Sheaf.Module.Rank.FrameCoverRank

/-!
# Rank measured by specialization of a finite frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite holomorphicGerms Oka.Transfer
open scoped moduleStalk

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

variable (hcov : ∀ x, ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (_ : Fintype I)
    (s : I → onOpen N U), IsFreeTuple s)

include hcov

theorem isLocallyConstant_finrank_moduleFibre :
    IsLocallyConstant (fun x ↦ Module.finrank ℂ (moduleFibre N x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨U,hx,I,hI,s,hs⟩ := hcov x
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact (hs.finrank_moduleFibre hy).trans (hs.finrank_moduleFibre hx).symm

theorem nonempty_frameCover_of_finrank_moduleFibre [PreconnectedSpace X] (x : X)
    (hx : Module.finrank ℂ (moduleFibre N x) = 1) : Nonempty (FrameCover N X) := by
  obtain ⟨U,hu,I,hI,s,hs⟩ := hcov x
  exact hs.nonempty_frameCover_of_card_one hcov ⟨x,hu⟩ ((hs.finrank_moduleFibre hu).symm.trans hx)

end HolomorphicModule

end ComplexGeometry
