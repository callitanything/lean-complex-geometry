module

public import ComplexGeometry.Sheaf.Module.Coordinates.GermCombination
public import ComplexGeometry.Sheaf.Coherent.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Presenting the stalk relations by a single matrix in a neighbourhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicModule

open CategoryTheory Opposite holomorphicGerms Oka.Transfer
open scoped moduleStalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- On a single neighbourhood the columns of the matrix of germs generate
the kernel for each of the stalks. No linear independence is required. -/
theorem exists_matrix_of_germ_relations (hc : IsCoherent N) (s : I → onOpen N U)
    (hx : x ∈ U) :
    ∃ (V : Opens X) (e : V ≤ U) (_ : x ∈ V) (J : Type) (_ : Fintype J)
      (A : Matrix I J (HolomorphicFunction E V)), ∀ y : X, ∀ hy : y ∈ V,
        (germCombination s (e hy)).ker =
          Submodule.span (holomorphicGerms E y) (range (A.map (ofOpen E hy)).col) := by
  obtain ⟨V,e,hxV,J,hJ,G,hG,hgen⟩ := Oka.Transfer.solved N U hc s x hx
  let A : Matrix I J (HolomorphicFunction E V) := Matrix.of (fun i j ↦ G j i)
  refine ⟨V,e,hxV,J,hJ,A,fun y hy ↦ le_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨W,i,hw,f,hf,ha'⟩ := exists_relation_of_mem_ker_germCombination e hy ha
    obtain ⟨T,k,ht,b,hb⟩ := hgen W i f hf y hw
    change J → HolomorphicFunction E T at b
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun j ↦ ofOpen E ht (b j),?_⟩
    funext l
    have hr : (∑ j, b j * holomorphicRestrict (k.trans i) (A l j)) =
        holomorphicRestrict k (f l) := hb l
    rw [Finset.sum_apply, ← ha' l, ← ofOpen_restrict k ht, ← hr, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul,ofOpen_restrict]
    rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact IsRelation.mem_ker_germCombination (s := s) (e := e)
      (f := fun i ↦ A i j) (hG j) hy

end ComplexGeometry.HolomorphicModule
