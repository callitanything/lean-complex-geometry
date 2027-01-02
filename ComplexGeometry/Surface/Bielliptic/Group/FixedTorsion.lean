module

public import ComplexGeometry.Surface.Bielliptic.Group.Type
import ComplexGeometry.Algebra.Lattice.Rotation.EllipticRotation
import ComplexGeometry.Surface.Bielliptic.Group.SquarePeriods
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Fixed torsion points for the seven bi-elliptic actions
-/

public section

namespace ComplexGeometry

private theorem prime_period (F : Submodule ℤ ℂ) {p : ℕ} (hp : p.Prime)
    (v : ℂ) (h : p • v ∈ F) (hn : v ∉ F) : ∀ l : ℕ, l • v ∈ F ↔ p ∣ l := by
  have ho : addOrderOf (F.mkQ v) = p := by
    have hd : addOrderOf (F.mkQ v) ∣ p := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h
    rcases (Nat.dvd_prime hp).mp hd with h1 | hp'
    · have hh := AddMonoid.addOrderOf_eq_one_iff.mp h1
      exact (hn ((Submodule.Quotient.mk_eq_zero F).mp hh)).elim
    · exact hp'
  intro l
  rw [← Submodule.Quotient.mk_eq_zero F, ← Submodule.mkQ_apply, map_nsmul,
    ← addOrderOf_dvd_iff_nsmul_eq_zero, ho]

private theorem square_I_stable : ∀ w ∈ squareLattice, Complex.I * w ∈ squareLattice := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    fin_cases i
    · apply Submodule.subset_span
      refine ⟨1, ?_⟩
      simp [Complex.coe_basisOneI]
    · have hone : (1 : ℂ) ∈ squareLattice := Submodule.subset_span ⟨0, by simp [Complex.coe_basisOneI]⟩
      simpa [Complex.coe_basisOneI] using squareLattice.neg_mem hone
  | zero => simp
  | add x y hx hy ihx ihy => simpa [mul_add] using squareLattice.add_mem ihx ihy
  | smul c x hx ih => simpa [mul_zsmul, mul_comm, mul_left_comm, mul_assoc] using squareLattice.smul_mem c ih

theorem exists_fixed_torsion {n m : ℕ} (ht : BiellipticType n m) :
    ∃ (c : ℂ) (F : Submodule ℤ ℂ) (_ : DiscreteTopology F),
      IsZLattice ℝ F ∧ IsPrimitiveRoot c n ∧ (∀ w ∈ F, c * w ∈ F) ∧
      ∃ v : ℂ, c * v - v ∈ F ∧ ∀ l : ℕ, l • v ∈ F ↔ m ∣ l := by
  classical
  have htriv (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
      ∃ (c : ℂ) (F : Submodule ℤ ℂ) (_ : DiscreteTopology F),
        IsZLattice ℝ F ∧ IsPrimitiveRoot c n ∧ (∀ w ∈ F, c * w ∈ F) ∧
        ∃ v : ℂ, c * v - v ∈ F ∧ ∀ l : ℕ, l • v ∈ F ↔ 1 ∣ l := by
    obtain ⟨c, F, hd, hl, hc, hs⟩ := exists_lattice_of_elliptic_order (n := n)
      (by omega)
    refine ⟨c, F, hd, hl, hc, hs, 0, ?_, ?_⟩ <;> simp
  have hone : (1 : ℂ) ∈ squareLattice :=
    Submodule.subset_span ⟨0, by simp [Complex.coe_basisOneI]⟩
  have hI : Complex.I ∈ squareLattice :=
    Submodule.subset_span ⟨1, by simp [Complex.coe_basisOneI]⟩
  have hhalf : (1 / 2 : ℂ) ∉ squareLattice := by
    intro h
    have h' := (div_mem_squareLattice_iff (k := 1) (n := 2) (by decide)).mp (by simpa using h)
    norm_num at h'
  have hIhalf : ((1 + Complex.I) / 2 : ℂ) ∉ squareLattice := by
    intro h
    obtain ⟨z, hz⟩ := squareLattice_re_integer ⟨_, h⟩
    have hz' : (z : ℝ) = 1 / 2 := by
      simpa [Complex.div_re, Complex.normSq_apply] using hz.symm
    have hz'' : (2 * z : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * z = 1 by linarith)
    omega
  rcases ht with ⟨rfl, hm | hm⟩ | ⟨rfl, hm | hm⟩ | ⟨rfl, hm | hm⟩ | ⟨rfl, rfl⟩
  · subst m; exact htriv 2 (by simp)
  · subst m
    refine ⟨-1, squareLattice, inferInstance, inferInstance, IsPrimitiveRoot.neg_one 0 (by decide),
      (fun w hw ↦ by simpa using squareLattice.neg_mem hw), 1 / 2, ?_, ?_⟩
    · convert squareLattice.neg_mem hone using 1; norm_num
    · apply prime_period squareLattice (by decide) _ ?_ hhalf
      convert hone using 1; norm_num [nsmul_eq_mul]
  · subst m; exact htriv 3 (by simp)
  · subst m
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hquad : ω ^ 2 + ω + 1 = 0 := by
      have h := hω.isRoot_cyclotomic (by decide)
      simpa [Polynomial.cyclotomic_three, Polynomial.IsRoot.def] using h
    have hωim : ω.im ≠ 0 := by
      intro h
      have hh := congrArg Complex.re hquad
      simp [pow_two, Complex.mul_re, h] at hh
      nlinarith [sq_nonneg (ω.re + 1 / 2)]
    let v : Fin 2 → ℂ := ![1, ω]
    have hind : LinearIndependent ℝ v := by
      rw [linearIndependent_fin2]
      constructor
      · intro h
        have hh := congrArg Complex.im h
        simp [v] at hh
        exact hωim hh
      · intro r h
        have hh := congrArg Complex.im h
        simp [v] at hh
        have hr : r = 0 := hh.resolve_right hωim
        subst r
        simp [v] at h
    let β : Module.Basis (Fin 2) ℝ ℂ :=
      basisOfLinearIndependentOfCardEqFinrank' v hind (by simp [Complex.finrank_real_complex])
    let F : Submodule ℤ ℂ := Submodule.span ℤ (Set.range β)
    let : DiscreteTopology F := inferInstance
    let : IsZLattice ℝ F := inferInstance
    have hβ0 : β 0 = 1 := by simp [β, v]
    have hβ1 : β 1 = ω := by simp [β, v]
    have hF1 : (1 : ℂ) ∈ F := Submodule.subset_span ⟨0, hβ0⟩
    have hFω : ω ∈ F := Submodule.subset_span ⟨1, hβ1⟩
    have hstable : ∀ w ∈ F, ω * w ∈ F := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · simpa [hβ0] using hFω
        · change ω * β 1 ∈ F
          rw [hβ1]
          have h := F.neg_mem (F.add_mem hF1 hFω)
          have he : ω * ω = -(1 + ω) := by linear_combination hquad
          simpa [he] using h
      | zero => simp
      | add x y hx hy ihx ihy => simpa [mul_add] using F.add_mem ihx ihy
      | smul c x hx ih => simpa [mul_zsmul, mul_comm, mul_left_comm, mul_assoc] using F.smul_mem c ih
    have hrep : β.repr ((1 - ω) / 3) 0 = 1 / 3 := by
      have he : ((1 - ω) / 3 : ℂ) = (1 / 3 : ℝ) • β 0 + (-1 / 3 : ℝ) • β 1 := by
        rw [hβ0, hβ1]
        change (1 - ω) / 3 = ((1 / 3 : ℝ) : ℂ) * 1 + ((-1 / 3 : ℝ) : ℂ) * ω
        push_cast
        ring
      rw [he, map_add, map_smul, map_smul]
      simp
    have hn : ((1 - ω) / 3 : ℂ) ∉ F := by
      intro h
      obtain ⟨z, hz⟩ := (β.mem_span_iff_repr_mem ℤ ((1 - ω) / 3)).mp h 0
      have hz' : (z : ℝ) = 1 / 3 := by simpa [hrep] using hz
      have hz'' : (3 * z : ℤ) = 1 := by exact_mod_cast (show (3 : ℝ) * z = 1 by linarith)
      omega
    refine ⟨ω, F, inferInstance, inferInstance, hω, hstable, (1 - ω) / 3, ?_, ?_⟩
    · convert hFω using 1
      linear_combination -(1 / 3 : ℂ) * hquad
    · apply prime_period F (by decide) _ ?_ hn
      convert F.sub_mem hF1 hFω using 1; simp [nsmul_eq_mul]; ring
  · subst m; exact htriv 4 (by simp)
  · subst m
    refine ⟨Complex.I, squareLattice, inferInstance, inferInstance, Complex.isPrimitiveRoot_I,
      square_I_stable, (1 + Complex.I) / 2, ?_, ?_⟩
    · convert squareLattice.neg_mem hone using 1
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    · apply prime_period squareLattice (by decide) _ ?_ hIhalf
      convert squareLattice.add_mem hone hI using 1; simp [nsmul_eq_mul]; ring
  · exact htriv 6 (by simp)

end ComplexGeometry
