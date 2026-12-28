module

public import ComplexGeometry.Sheaf.Module.Local.ModuleFibreBasis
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

/-- The images of a finite frame form a complex basis of the fibre. -/
def IsFreeTuple.fibreBasis (h : IsFreeTuple s) (hx : x ∈ U) : Basis I ℂ (moduleFibre N x) :=
  moduleFibreBasis (h.stalkBasis hx)

theorem IsFreeTuple.fibreBasis_apply (h : IsFreeTuple s) (hx : x ∈ U) (i : I) :
    h.fibreBasis hx i = moduleFibreMap N x (moduleGerm N hx (s i)) := by
  rw [IsFreeTuple.fibreBasis, moduleFibreBasis_apply, h.stalkBasis_apply]
  rfl

theorem IsFreeTuple.finrank_moduleFibre (h : IsFreeTuple s) (hx : x ∈ U) :
    finrank ℂ (moduleFibre N x) = Fintype.card I :=
  finrank_eq_card_basis (h.fibreBasis hx)

end HolomorphicModule

end ComplexGeometry
