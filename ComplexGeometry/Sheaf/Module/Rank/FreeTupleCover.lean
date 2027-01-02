module

import ComplexGeometry.Sheaf.Module.Tuple.TupleProjection
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# A cover by finite frames gives a locally free module sheaf
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.Stein.Thickening
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

/-- The local section criterion implies local freeness in Mathlib. -/
theorem isLocallyFree_of_freeTuples
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∃ (I : Type) (_ : Fintype I) (s : I → onOpen N U), IsFreeTuple s) :
    N.IsLocallyFree := by
  classical
  choose U hU I hI s hs using h
  let φ (x : X) := by
    letI : Fintype (I x) := hI x
    exact tupleMap (s x)
  have hi (x : X) : IsIso (φ x) := by
    let : Fintype (I x) := hI x
    exact (hs x).isIso_tupleMap
  let G : N.LocalGeneratorsData.{0} := {
    I := X
    X := U
    coversTop := (Opens.coversTop_iff X U).mpr (by
      apply top_unique
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hU x⟩)
    generators := fun x ↦ by
      letI : Fintype (I x) := hI x
      letI : IsIso (φ x) := hi x
      exact (SheafOfModules.free.generatingSections
        (R := (holomorphicStructureSheaf E X).over (U x)) (I x)).ofEpi (φ x) }
  refine ⟨⟨G, ?_⟩⟩
  constructor
  intro x
  let : Fintype (I x) := hI x
  let : IsIso (φ x) := hi x
  change IsIso ((SheafOfModules.free.generatingSections
    (R := (holomorphicStructureSheaf E X).over (U x)) (I x)).ofEpi (φ x)).π
  rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
  erw [Category.id_comp]
  exact hi x

end HolomorphicModule

end ComplexGeometry
