module

public import ComplexGeometry.Sheaf.Module.Local.ModuleFiberBasis
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleStalkBasis

/-!
# The basis at a point obtained from a local frame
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
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

open Module

/-- The images of a finite frame form a complex basis of the fiber. -/
def IsFreeTuple.fiberBasis (h : IsFreeTuple s) (hx : x ∈ U) : Basis I ℂ (moduleFiber N x) :=
  moduleFiberBasis (h.stalkBasis hx)

theorem IsFreeTuple.fiberBasis_apply (h : IsFreeTuple s) (hx : x ∈ U) (i : I) :
    h.fiberBasis hx i = moduleFiberMap N x (moduleGerm N hx (s i)) := by
  rw [IsFreeTuple.fiberBasis, moduleFiberBasis_apply, h.stalkBasis_apply]
  rfl

theorem IsFreeTuple.finrank_moduleFiber (h : IsFreeTuple s) (hx : x ∈ U) :
    finrank ℂ (moduleFiber N x) = Fintype.card I :=
  finrank_eq_card_basis (h.fiberBasis hx)

end HolomorphicModule

end ComplexGeometry
