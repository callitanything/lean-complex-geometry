module

public import ComplexGeometry.Algebra.Lattice.Complex.LatticeTrace

/-!
# Finite enlargements of a full lattice
-/

public section

open Set

namespace ComplexGeometry

theorem isZLattice_of_bounded_denominators {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L M : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hle : L ≤ M) {n : ℕ} (hn : 0 < n) (hm : ∀ x ∈ M, n • x ∈ L) :
    ∃ _ : DiscreteTopology M, IsZLattice ℝ M := by
  let f : M → L := fun x => ⟨n • x.val, hm x.val x.property⟩
  have hd : DiscreteTopology M := by
    apply DiscreteTopology.of_continuous_injective (f := f)
    · apply Continuous.subtype_mk
      have hc : Continuous (fun x : M => (n : ℝ) • x.val) := by fun_prop
      simpa only [Nat.cast_smul_eq_nsmul] using hc
    · intro x y he
      apply Subtype.ext
      have hh := congrArg (fun z : L => z.val) he
      have hh' : (n : ℝ) • x.val = (n : ℝ) • y.val := by
        simpa only [Nat.cast_smul_eq_nsmul] using hh
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hh'' := congrArg (fun v : E => (n : ℝ)⁻¹ • v) hh'
      simpa [smul_smul, hn'] using hh''
  refine ⟨hd, ?_⟩
  constructor
  apply top_unique
  calc
    ⊤ = Submodule.span ℝ (L : Set E) := IsZLattice.span_top.symm
    _ ≤ Submodule.span ℝ (M : Set E) := Submodule.span_mono hle

theorem isZLattice_of_contains_multiples {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L M : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hle : M ≤ L) (hm : ∀ x ∈ L, ∃ n : ℕ, 0 < n ∧ n • x ∈ M) :
    ∃ _ : DiscreteTopology M, IsZLattice ℝ M := by
  have hd : DiscreteTopology M := DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_subtypeVal.subtype_mk _)
    (Submodule.inclusion_injective hle)
  refine ⟨hd, ⟨top_unique ?_⟩⟩
  rw [← IsZLattice.span_top (K := ℝ) (L := L)]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨k, hk, hvk⟩ := hm x hx
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : k • x ∈ Submodule.span ℝ (M : Set E) := Submodule.subset_span hvk
  change x ∈ Submodule.span ℝ (M : Set E)
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk', one_smul] using
    (Submodule.smul_mem _ (k : ℝ)⁻¹ h)

end ComplexGeometry
