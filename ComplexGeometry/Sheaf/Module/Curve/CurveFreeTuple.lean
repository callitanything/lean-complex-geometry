module

public import ComplexGeometry.Sheaf.Module.Local.MinimalGenerators
public import ComplexGeometry.Sheaf.Module.Curve.RelationGerm
public import ComplexGeometry.Sheaf.Module.Rank.IndependentNear

/-!
# Finite frames of coherent modules on a smooth curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold CategoryTheory
open Oka.Transfer Oka.Stein.Thickening
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ∞ X] [T2Space X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ X)}
  {U V : Opens X} {x : X}

/-- Every point has a neighbourhood with a finite frame when no nonzero
global section can be supported at a point. -/
theorem exists_freeTuple_of_hasNoPointSections (hc : IsCoherent N)
    (h : HasNoPointSections N) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (s : I → onOpen N U),
      IsFreeTuple s := by
  obtain ⟨U, hxU, I, hI, s, hs, hm⟩ := exists_minimal_generators hc.1 x
  let : Fintype I := hI
  obtain ⟨W, e, hxW, hi⟩ := independent_near_of_relations_zero hc hxU
    (fun {V} e hx {f} hf ↦ hm.relation_zero_near h e hx hf)
  exact ⟨W, hxW, I, hI, fun i ↦ restrict N e (s i), hs.cut e, hi⟩

end HolomorphicModule

end ComplexGeometry
