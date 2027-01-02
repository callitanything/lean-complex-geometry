module

import ComplexGeometry.Sheaf.Module.Rank.IndependentNear
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# A single independent germ of a coherent module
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

/-- A section whose germ has zero annihilator generates a free cyclic
submodule throughout some neighborhood. -/
theorem independent_single_near (hc : IsCoherent N) (hx : x ∈ U) (s : onOpen N U)
    (h : ∀ u : holomorphicGerms E x, u • moduleGerm N hx s = 0 → u = 0) :
    ∃ (W : Opens X) (k : W ≤ U), x ∈ W ∧ Independent (fun _ : Unit ↦ restrict N k s) := by
  apply independent_near_of_relations_zero (s := fun _ : Unit ↦ s) hc hx
  intro V e hv f hf
  change ∑ i, f i • restrict N e s = 0 at hf
  simp only [Fintype.sum_unique] at hf
  have he : ofOpen E hv (f ()) = 0 := by
    apply h
    rw [← moduleGerm_res e hv s, ofOpen_smul_moduleGerm]
    exact (congrArg (moduleGerm N hv) hf).trans (map_zero _)
  obtain ⟨W,hw,k,l,hkl⟩ := ofOpen_eq (he.trans (map_zero (ofOpen E hv)).symm)
  refine ⟨W,k,hw,?_⟩
  rintro ⟨⟩
  exact hkl.trans (map_zero _)

end HolomorphicModule

end ComplexGeometry
