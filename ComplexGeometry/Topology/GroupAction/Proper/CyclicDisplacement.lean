module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Discrete displacement transverse to a properly discontinuous action
-/

public section

open Set

namespace ComplexGeometry

theorem properlyDiscontinuousSMul_of_cyclic_displacement {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (H L : Subgroup G) [ProperlyDiscontinuousSMul L X] (d : G)
    (he : ∀ g ∈ H, ∃ l ∈ L, ∃ n : ℤ, g = l * d ^ n)
    (f : X → ℝ) (hf : Continuous f) (hl : ∀ l ∈ L, ∀ x : X, f (l • x) = f x)
    (hd : ∀ x : X, f (d • x) = f x + 1) : ProperlyDiscontinuousSMul H X := by
  classical
  have hdi (x : X) : f (d⁻¹ • x) = f x - 1 := by
    have hh := hd (d⁻¹ • x)
    simp only [smul_smul, mul_inv_cancel, one_smul] at hh
    linarith
  have hz (n : ℤ) (x : X) : f (d ^ n • x) = f x + n := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, mul_smul, hd, ih]
      push_cast
      ring
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, mul_smul, hdi, ih]
      push_cast
      ring
  refine ⟨?_⟩
  intro K T hK hT
  let C : Set ℝ := (fun xy : X × X ↦ f xy.2 - f xy.1) '' (K ×ˢ T)
  have hC : IsCompact C := (hK.prod hT).image (by fun_prop)
  let N : Set ℤ := (fun n : ℤ ↦ (n : ℝ)) ⁻¹' C
  have hN : N.Finite := (Int.isClosedEmbedding_coe_real.isCompact_preimage hC).finite_of_discrete
  let A (n : ℤ) : Set L := {l | (((l : L) • ·) '' ((fun x : X ↦ d ^ n • x) '' K) ∩ T).Nonempty}
  have hA (n : ℤ) : (A n).Finite := by
    apply ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    · exact hK.image (continuous_const_smul (d ^ n))
    · exact hT
  have hfin : (⋃ n ∈ N, (fun l : L ↦ (l : G) * d ^ n) '' A n).Finite :=
    hN.biUnion (fun n _ ↦ (hA n).image _)
  apply (hfin.preimage Subtype.val_injective.injOn).subset
  intro g hg
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := hg
  obtain ⟨l, hlL, n, hgEq⟩ := he g.val g.property
  change g.val • x = y at hxy
  rw [hgEq] at hxy
  have hNn : n ∈ N := by
    change (n : ℝ) ∈ C
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    change f y - f x = (n : ℝ)
    rw [← hxy, mul_smul, hl l hlL, hz]
    ring
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hNn, ?_⟩⟩
  refine ⟨⟨l, hlL⟩, ?_, hgEq.symm⟩
  refine ⟨y, ⟨d ^ n • x, ⟨x, hx, rfl⟩, ?_⟩, hy⟩
  simpa [mul_smul] using hxy

end ComplexGeometry
