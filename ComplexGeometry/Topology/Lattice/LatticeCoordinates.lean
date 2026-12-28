module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Covering.Quotient

/-!
# Proper actions and compact quotients in lattice coordinates
-/

public section

open Set Function

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem properlyDiscontinuousSMul_of_displacement
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (a : G → L) (ha : Injective a) (d : X × X → E) (hd : Continuous d)
    (he : ∀ (g : G) (x : X), d (x, g • x) = (a g : E)) :
    ProperlyDiscontinuousSMul G X := by
  refine ⟨?_⟩
  intro K T hK hT
  let C : Set E := d '' (K ×ˢ T)
  have hC : IsCompact C := (hK.prod hT).image hd
  have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hfinite : {u : L | (u : E) ∈ C}.Finite :=
    (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hC).finite_of_discrete
  apply (hfinite.preimage ha.injOn).subset
  intro g hg
  obtain ⟨_, ⟨x, hx, hxy⟩, hy⟩ := hg
  change (a g : E) ∈ C
  refine ⟨(x, g • x), ⟨hx, ?_⟩, he g x⟩
  change g • x ∈ T
  change g • x = _ at hxy
  exact hxy.symm ▸ hy

theorem exists_compact_lattice_representatives [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ K : Set E, IsCompact K ∧ ∀ z : E, ∃ u : L, z + (u : E) ∈ K := by
  classical
  have := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  refine ⟨(b.ofZLatticeBasis ℝ).parallelepiped,
    (b.ofZLatticeBasis ℝ).parallelepiped.isCompact, ?_⟩
  intro z
  let x' : L := b.repr.symm (Finsupp.equivFunOnFinite.symm
    fun i ↦ ⌊(b.ofZLatticeBasis ℝ).repr z i⌋)
  refine ⟨-x', ?_⟩
  simp [parallelepiped_basis_eq, x', Int.floor_le, Int.lt_floor_add_one,
    le_of_lt, add_comm (1 : ℝ)]

end ComplexGeometry
