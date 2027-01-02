module

import ComplexGeometry.Surface.Bielliptic.Group.FixedTorsion
public import ComplexGeometry.Surface.Bielliptic.Group.Data
public import ComplexGeometry.Surface.Bielliptic.Group.Type
import ComplexGeometry.Algebra.Lattice.Complex.ProductLattice

/-!
# Realization of the seven generator pairs
-/

public section

namespace ComplexGeometry

private theorem independent_square_periods {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (k l : ℕ) :
    k • (1 / (n : ℂ)) + l • (Complex.I / (m : ℂ)) ∈ squareLattice ↔ n ∣ k ∧ m ∣ l := by
  classical
  let z : ℂ := k • (1 / (n : ℂ)) + l • (Complex.I / (m : ℂ))
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hzre : z.re = ((k : ℂ) / n).re := by
    simp [z, nsmul_eq_mul, Complex.div_re, Complex.normSq_apply]
    field_simp
  have hzim : z.im = ((l : ℂ) / m).re := by
    simp [z, nsmul_eq_mul, Complex.div_im, Complex.div_re, Complex.normSq_apply]
    field_simp
  constructor
  · intro hz
    have hcoords := (Complex.basisOneI.mem_span_iff_repr_mem ℤ z).mp hz
    have hreal : (k : ℂ) / n ∈ squareLattice := by
      apply (Complex.basisOneI.mem_span_iff_repr_mem ℤ _).mpr
      intro i
      fin_cases i
      · simpa [Complex.coe_basisOneI_repr, hzre] using hcoords 0
      · simp [Complex.coe_basisOneI_repr, Complex.div_im]
    have himag : (l : ℂ) / m ∈ squareLattice := by
      apply (Complex.basisOneI.mem_span_iff_repr_mem ℤ _).mpr
      intro i
      fin_cases i
      · simpa [Complex.coe_basisOneI_repr, hzim] using hcoords 1
      · simp [Complex.coe_basisOneI_repr, Complex.div_im]
    exact ⟨(div_mem_squareLattice_iff hn).mp hreal,
      (div_mem_squareLattice_iff hm).mp himag⟩
  · rintro ⟨hk, hl⟩
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hl
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hone : (1 : ℂ) ∈ squareLattice :=
      Submodule.subset_span ⟨0, by simp [Complex.coe_basisOneI]⟩
    have hi : Complex.I ∈ squareLattice :=
      Submodule.subset_span ⟨1, by simp [Complex.coe_basisOneI]⟩
    have h := squareLattice.add_mem (squareLattice.nsmul_mem hone a) (squareLattice.nsmul_mem hi b)
    convert h using 1
    simp [nsmul_eq_mul, Nat.cast_mul]
    field_simp

theorem BiellipticType.nonempty {n m : ℕ} (h : BiellipticType n m) :
    Nonempty (BiellipticData n m) := by
  obtain ⟨c, F, hdisc, hfull, hc, hpres, v, hv, hperiod⟩ := exists_fixed_torsion h
  let : DiscreteTopology F := hdisc
  let : IsZLattice ℝ F := hfull
  exact ⟨{ base := squareLattice
           fiber := F
           b := 1 / n
           u := Complex.I / m
           v := v
           c := c
           nontrivial := h.one_lt
           positive := h.pos
           primitive := hc
           preserves := hpres
           fixed := hv
           independent := independent_square_periods (lt_trans Nat.zero_lt_one h.one_lt) h.pos
           period := hperiod }⟩

end ComplexGeometry
