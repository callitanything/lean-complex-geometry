module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-!
# A lattice of rank at least two is not virtually cyclic
-/

public section

open Module Function

namespace ComplexGeometry

theorem not_virtuallyCyclic_lattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (he : 2 ≤ finrank ℝ E) :
    ¬Group.IsVirtuallyCyclic (Multiplicative L) := by
  classical
  intro hv
  let : Group.IsVirtuallyCyclic (Multiplicative L) := hv
  obtain ⟨H, hcyc, hfinite⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex (Multiplicative L)
  let : IsCyclic H := hcyc
  let : H.FiniteIndex := hfinite
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := H)
  let v : E := (Multiplicative.toAdd a.val : L).val
  let S : Submodule ℝ E := ℝ ∙ v
  have hindex : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero
  have hL : ∀ x : L, (x : E) ∈ S := by
    intro x
    let u : H := ⟨(Multiplicative.ofAdd x) ^ H.index, H.pow_index_mem _⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha u)
    have hvec : (H.index : ℝ) • (x : E) = (k : ℝ) • v := by
      have hh := congrArg (fun w : H ↦ (Multiplicative.toAdd w.val : L).val) hk
      simpa [u, v, ← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] using hh.symm
    have hv : (k : ℝ) • v ∈ S := S.smul_mem _ (Submodule.mem_span_singleton_self v)
    rw [← hvec] at hv
    have := S.smul_mem (H.index : ℝ)⁻¹ hv
    simpa [smul_smul, inv_mul_cancel₀ hindex] using this
  have hspan : S = ⊤ := by
    apply top_unique
    rw [← IsZLattice.span_top (K := ℝ) (L := L)]
    apply Submodule.span_le.mpr
    intro x hx
    exact hL ⟨x, hx⟩
  have hdim : finrank ℝ E ≤ 1 := by
    have hsmall : finrank ℝ S ≤ 1 := by
      simpa [S] using (finrank_span_le_card ({v} : Set E))
    have ht : finrank ℝ (⊤ : Submodule ℝ E) ≤ 1 := by
      rw [← hspan]
      exact hsmall
    simpa only [finrank_top] using ht
  omega

end ComplexGeometry
