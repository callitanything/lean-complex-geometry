module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lattices preserved by rotations of elliptic curves

The square lattice suffices for orders one, two and four. The other two
orders are realized on a lattice spanned by one and a nonreal root.
-/

public section

namespace ComplexGeometry

private theorem lattice_of_quadratic (ζ : ℂ) (hζ : ζ.im ≠ 0) (a b : ℤ)
    (hquad : ζ * ζ = (a : ℂ) + (b : ℂ) * ζ) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∀ z ∈ L, ζ * z ∈ L := by
  classical
  let v : Fin 2 → ℂ := ![1, ζ]
  have hind : LinearIndependent ℝ v := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      have hh := congrArg Complex.im h
      simp [v] at hh
      exact hζ hh
    · intro r h
      have hh := congrArg Complex.im h
      simp [v] at hh
      have hr : r = 0 := hh.resolve_right hζ
      subst r
      simp [v] at h
  let B : Module.Basis (Fin 2) ℝ ℂ :=
    basisOfLinearIndependentOfCardEqFinrank' v hind (by simp [Complex.finrank_real_complex])
  let L := Submodule.span ℤ (Set.range B)
  have h1 : (1 : ℂ) ∈ L := by
    apply Submodule.subset_span
    exact ⟨0, by simp [B, v]⟩
  have hζ' : ζ ∈ L := by
    apply Submodule.subset_span
    exact ⟨1, by simp [B, v]⟩
  refine ⟨L, inferInstance, inferInstance, ?_⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · simpa [B, v] using hζ'
    · have ha : (a : ℂ) ∈ L := by simpa using L.smul_mem a h1
      have hb : (b : ℂ) * ζ ∈ L := by simpa using L.smul_mem b hζ'
      simpa [B, v, hquad] using L.add_mem ha hb
  | zero => simp
  | add x y hx hy ihx ihy => simpa [mul_add] using L.add_mem ihx ihy
  | smul c x hx ih => simpa [mul_zsmul, mul_assoc, mul_comm, mul_left_comm] using L.smul_mem c ih

/-- Existence of a full lattice stable under multiplication by a primitive
root of the given order. -/
theorem exists_lattice_of_elliptic_order {n : ℕ}
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
    ∃ (ζ : ℂ) (L : Submodule ℤ ℂ) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧ IsPrimitiveRoot ζ n ∧ ∀ z ∈ L, ζ * z ∈ L := by
  obtain ⟨L, hdisc, hlattice, hI⟩ := lattice_of_quadratic Complex.I (by simp) (-1) 0 (by simp)
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, L, hdisc, hlattice, IsPrimitiveRoot.one, ?_⟩
    intro z hz
    simpa using hz
  · refine ⟨-1, L, hdisc, hlattice, ?_, ?_⟩
    · exact IsPrimitiveRoot.neg_one 0 (by norm_num)
    · intro z hz
      simpa using L.neg_mem hz
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hp : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hq : ζ ^ 2 + ζ + 1 = 0 := by
      have h := hp.isRoot_cyclotomic (by decide)
      simpa [Polynomial.cyclotomic_three, Polynomial.IsRoot.def] using h
    have hi : ζ.im ≠ 0 := by
      intro hi
      have h := congrArg Complex.re hq
      simp [pow_two, Complex.mul_re, hi] at h
      nlinarith [sq_nonneg (ζ.re + 1 / 2)]
    have hquad : ζ * ζ = (-1 : ℂ) + (-1 : ℂ) * ζ := by
      linear_combination hq
    obtain ⟨L', hd', hl', ht'⟩ := lattice_of_quadratic ζ hi (-1) (-1) (by simpa using hquad)
    exact ⟨ζ, L', hd', hl', hp, ht'⟩
  · exact ⟨Complex.I, L, hdisc, hlattice, Complex.isPrimitiveRoot_I, hI⟩
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
    have hp : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
    have hq : ζ ^ 2 - ζ + 1 = 0 := by
      have h := hp.isRoot_cyclotomic (by decide)
      simpa [Polynomial.cyclotomic_six, Polynomial.IsRoot.def] using h
    have hi : ζ.im ≠ 0 := by
      intro hi
      have h := congrArg Complex.re hq
      simp [pow_two, Complex.mul_re, hi] at h
      nlinarith [sq_nonneg (ζ.re - 1 / 2)]
    have hquad : ζ * ζ = (-1 : ℂ) + (1 : ℂ) * ζ := by
      linear_combination hq
    obtain ⟨L', hd', hl', ht'⟩ := lattice_of_quadratic ζ hi (-1) 1 (by simpa using hquad)
    exact ⟨ζ, L', hd', hl', hp, ht'⟩

end ComplexGeometry
