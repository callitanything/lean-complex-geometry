module

public import ComplexGeometry.Surface.Inoue.Group.ComplexEigenbasis
public import ComplexGeometry.Surface.Inoue.TypeM.Basis
public import ComplexGeometry.Surface.Inoue.TypeM.Quotient

/-!
# The four generators of the first Inoue family
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.InoueMatrix

open UpperAffine

variable (d : InoueMatrix)

theorem matrix_action (i : Fin 3) :
    InoueMData.linear d.a d.b (d.u i, d.v i) =
      ∑ j, d.M i j • (d.u j, d.v j) := by
  apply Prod.ext
  · simpa [InoueMData.linear, Prod.fst_sum, zsmul_eq_mul] using (d.real_eigen i).symm
  simpa [InoueMData.linear, Prod.snd_sum, zsmul_eq_mul] using (d.complex_eigen i).symm

def data : InoueMData :=
  InoueMData.ofPeriods d.M d.det d.a d.b d.expands d.nonreal d.volume
    (fun i ↦ (d.u i, d.v i)) d.independent d.matrix_action

def period (i : Fin 3) := shift (d.u i) 0 (d.v i)

def generators : Set UpperAffine := insert d.data.step (range d.period)

theorem level_eq : d.data.extension.level = Subgroup.closure (range d.period) := by
  let K := Subgroup.closure (range d.period)
  let F : Multiplicative (ℝ × ℂ) →* UpperAffine :=
    { toFun := fun v ↦ shift v.toAdd.1 0 v.toAdd.2
      map_one' := rfl
      map_mul' := by
        intro v w
        change shift (v.toAdd.1 + w.toAdd.1) 0 (v.toAdd.2 + w.toAdd.2) =
          shift v.toAdd.1 0 v.toAdd.2 * shift w.toAdd.1 0 w.toAdd.2
        apply UpperAffine.ext <;> simp [shift, add_comm] }
  apply le_antisymm
  · change d.data.translation.range ≤ K
    rintro _ ⟨v, rfl⟩
    change F (.ofAdd v.toAdd.val) ∈ K
    have hv : v.toAdd.val ∈ Submodule.span ℤ (range (fun i ↦ (d.u i, d.v i))) :=
      v.toAdd.property
    have h : Submodule.span ℤ (range (fun i ↦ (d.u i, d.v i))) ≤
        (K.comap F).toAddSubgroup.toIntSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (show d.period i ∈ K from Subgroup.subset_closure (mem_range_self i))
    exact h hv
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  have h : (d.u i, d.v i) ∈ d.data.L := Submodule.subset_span ⟨i, rfl⟩
  exact ⟨.ofAdd ⟨_, h⟩, rfl⟩

theorem group_eq : d.data.extension.group = Subgroup.closure d.generators := by
  rw [UpperExtension.group, d.level_eq, generators, Set.insert_eq, Subgroup.closure_union,
    Subgroup.zpowers_eq_closure, sup_comm]
  rfl

theorem quotient : IsQuotientCoveringMap d.data.proj (Subgroup.closure d.generators) := by
  rw [← d.group_eq]
  exact d.data.quotient

end ComplexGeometry.InoueMatrix
