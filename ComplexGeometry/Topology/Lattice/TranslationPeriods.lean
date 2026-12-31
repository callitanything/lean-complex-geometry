module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# The full translation lattice of a locally injective periodic map

The periods of a local homeomorphism form a discrete subgroup. If this
subgroup contains a full lattice, it too is a lattice of full rank.
-/

@[expose] public section

open Function Set

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E]

/-- All translations preserving the fibers of a map. -/
def translationPeriods (p : E → Y) : Submodule ℤ E where
  carrier := {v | Periodic p v}
  zero_mem' := by intro x; rw [add_zero]
  add_mem' := fun hu hv ↦ Periodic.add_period hu hv
  smul_mem' := fun n _ hv ↦ Periodic.zsmul hv n

theorem mem_translationPeriods {p : E → Y} {v : E} :
    v ∈ translationPeriods p ↔ Periodic p v := Iff.rfl

theorem discrete_translationPeriods [TopologicalSpace Y] {p : E → Y}
    (hp : IsLocalHomeomorph p) : DiscreteTopology (translationPeriods p) := by
  obtain ⟨e, hzero, he⟩ := hp 0
  apply discreteTopology_of_isOpen_singleton_zero
  have hopen : IsOpen ((Subtype.val : translationPeriods p → E) ⁻¹' e.source) :=
    e.open_source.preimage continuous_subtypeVal
  convert hopen using 1
  ext v
  simp only [mem_singleton_iff, mem_preimage]
  constructor
  · rintro rfl
    exact hzero
  · intro hv
    apply Subtype.ext
    apply e.injOn hv hzero
    rw [← he]
    simpa using v.property 0

theorem isZLattice_translationPeriods [NormedSpace ℝ E] {p : E → Y}
    [DiscreteTopology (translationPeriods p)] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h : ∀ v ∈ L, Periodic p v) :
    IsZLattice ℝ (translationPeriods p) := by
  refine ⟨?_⟩
  apply top_unique
  calc
    ⊤ = Submodule.span ℝ (L : Set E) := (IsZLattice.span_top (K := ℝ) (L := L)).symm
    _ ≤ Submodule.span ℝ (translationPeriods p : Set E) :=
      Submodule.span_mono (fun x hx ↦ h x hx)

end ComplexGeometry
