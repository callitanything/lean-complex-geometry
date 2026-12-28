module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Products of lattices and torsion points of a square torus
-/

@[expose] public noncomputable section

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  (L : Submodule ℤ E) (P : Submodule ℤ F) [DiscreteTopology L] [DiscreteTopology P]

theorem discrete_product_lattice : DiscreteTopology (L.prod P) := by
  let f : (L.prod P) → L × P := fun x ↦
    (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  have hf : Continuous f := by fun_prop
  apply discreteTopology_of_isOpen_singleton_zero
  have he : f ⁻¹' {(0 : L × P)} = {0} := by
    ext x
    change f x = 0 ↔ x = 0
    constructor
    · intro hx
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val (congrArg Prod.fst hx)
      · exact congrArg Subtype.val (congrArg Prod.snd hx)
    · rintro rfl
      rfl
  rw [← he]
  exact hf.isOpen_preimage _ (isOpen_discrete _)

theorem isZLattice_prod [NormedSpace ℝ E] [NormedSpace ℝ F] [IsZLattice ℝ L]
    [IsZLattice ℝ P] [DiscreteTopology (L.prod P)] : IsZLattice ℝ (L.prod P) := by
  refine ⟨?_⟩
  change Submodule.span ℝ ((L : Set E) ×ˢ (P : Set F)) = ⊤
  rw [Submodule.span_prod_eq ℝ L.zero_mem P.zero_mem,
    IsZLattice.span_top (K := ℝ) (L := L), IsZLattice.span_top (K := ℝ) (L := P)]
  ext x
  simp

/-- The Gaussian integer lattice in the complex line. -/
abbrev squareLattice : Submodule ℤ ℂ := Submodule.span ℤ (Set.range Complex.basisOneI)

/-- The class of the reciprocal of the positive integer has that precise
additive order in the quotient by the square lattice. -/
theorem div_mem_squareLattice_iff {k n : ℕ} (hn : 0 < n) :
    (k : ℂ) / n ∈ squareLattice ↔ n ∣ k := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  constructor
  · intro hk
    have hcoord := (Complex.basisOneI.mem_span_iff_repr_mem ℤ ((k : ℂ) / n)).mp hk 0
    obtain ⟨z, hz⟩ := hcoord
    have hz' : (z : ℝ) = (k : ℝ) / n := by
      have hz'' : (z : ℝ) = (k : ℝ) * n / ((n : ℝ) * n) := by
        simpa [Complex.coe_basisOneI_repr, Complex.div_re] using hz
      field_simp at hz'' ⊢
      nlinarith
    have he : (k : ℝ) = (n : ℝ) * (z : ℝ) := by
      field_simp at hz'
      linarith
    have hdiv : (n : ℤ) ∣ (k : ℤ) := by
      refine ⟨z, ?_⟩
      exact_mod_cast he
    exact Int.natCast_dvd_natCast.mp hdiv
  · rintro ⟨t, rfl⟩
    have hone : (1 : ℂ) ∈ squareLattice := by
      apply Submodule.subset_span
      refine ⟨0, ?_⟩
      simp [Complex.coe_basisOneI]
    have ht : (t : ℂ) ∈ squareLattice := by
      simpa using (squareLattice.nsmul_mem hone t)
    simpa [Nat.cast_mul, mul_div_cancel_left₀ _ hnC] using ht

end ComplexGeometry
